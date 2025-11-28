#!/usr/bin/env python3
"""
CRUD Document Scanner GUI (single-file)

Features:
- GUI with 3 tabs: Results Table, CRUD Details, Logs
- Select folder to scan
- Option to scan all files or only previous month modified files
- Uses PyPDF2 for PDF, python-docx for DOCX, and plain text for TXT
- Threaded scanning so GUI doesn't freeze
- Real-time color logs (INFO/WARNING/ERROR)
- SHA256 hash calculation for each file
- Regex-based CRUD keyword detection with the exact keyword sets requested:
    Create: create, add, insert, new, generate
    Read: read, open, view, fetch, select
    Update: update, modify, edit, change
    Delete: delete, remove, erase, drop
- Table with filename, type, size, timestamps, hash, CRUD counts
- Sortable table by clicking headers
- Export options: JSON, CSV, HTML
- Status panel: total files scanned, total CRUD ops, create/read/update/delete counts
- Clean, organized, well-commented code
"""

import os
import sys
import threading
import queue
import time
import json
import csv
import hashlib
import traceback
from datetime import datetime, timedelta, timezone
from pathlib import Path
import re
import html
import math

try:
    import tkinter as tk
    from tkinter import ttk, filedialog, messagebox
except Exception:
    print("tkinter is required (usually included with Python).")
    raise

# External libs
try:
    from PyPDF2 import PdfReader
except Exception:
    PdfReader = None

try:
    from docx import Document
except Exception:
    Document = None

# --------------------------
# Configuration / Constants
# --------------------------

# CRUD keywords (exact lists requested) - case-insensitive matching with word boundaries
CRUD_KEYWORDS = {
    "Create": ["create", "add", "insert", "new", "generate"],
    "Read":   ["read", "open", "view", "fetch", "select"],
    "Update": ["update", "modify", "edit", "change"],
    "Delete": ["delete", "remove", "erase", "drop"],
}

# Precompile regex patterns for each CRU D type
CRUD_PATTERNS = {
    k: re.compile(r"\b(?:" + "|".join([re.escape(w) for w in v]) + r")\b", flags=re.IGNORECASE)
    for k, v in CRUD_KEYWORDS.items()
}

# Supported file types/extensions
SUPPORTED_EXTS = {".pdf", ".docx", ".txt"}

# GUI log levels and their tags/colors (colors are generic names; Tkinter may interpret)
LOG_LEVEL_TAGS = {
    "INFO": {"foreground": "black"},
    "SUCCESS": {"foreground": "green"},
    "WARNING": {"foreground": "orange"},
    "ERROR": {"foreground": "red"},
    "DEBUG": {"foreground": "gray"},
}

# --------------------------
# Utility functions
# --------------------------

def sha256_of_file(path, chunk_size=8192):
    """Compute SHA256 hash of file contents."""
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(chunk_size), b""):
            h.update(chunk)
    return h.hexdigest()

def human_readable_size(size_bytes):
    if size_bytes == 0:
        return "0 B"
    units = ["B","KB","MB","GB","TB"]
    i = int(math.floor(math.log(size_bytes, 1024)))
    p = math.pow(1024, i)
    s = round(size_bytes / p, 2)
    return f"{s} {units[i]}"

def format_ts(ts):
    """Format timestamp (float seconds since epoch) into readable string (local)."""
    try:
        return datetime.fromtimestamp(ts).strftime("%Y-%m-%d %H:%M:%S")
    except Exception:
        return str(ts)

def extract_text_from_pdf(path):
    """Extract text from a PDF using PyPDF2 PdfReader."""
    if PdfReader is None:
        raise RuntimeError("PyPDF2 not installed. Please pip install PyPDF2")
    text_parts = []
    try:
        reader = PdfReader(path)
        # Page iteration
        for page in reader.pages:
            try:
                page_text = page.extract_text() or ""
            except Exception:
                page_text = ""
            if page_text:
                text_parts.append(page_text)
    except Exception as e:
        # Could be an encrypted or corrupted PDF
        raise
    return "\n".join(text_parts)

def extract_text_from_docx(path):
    """Extract text from a DOCX using python-docx."""
    if Document is None:
        raise RuntimeError("python-docx not installed. Please pip install python-docx")
    doc = Document(path)
    parts = []
    for para in doc.paragraphs:
        parts.append(para.text)
    # Also tables? include text in tables
    for table in doc.tables:
        for row in table.rows:
            row_text = " | ".join(cell.text for cell in row.cells)
            parts.append(row_text)
    return "\n".join(parts)

def extract_text_from_txt(path, encoding="utf-8"):
    """Read plain text files. Try utf-8 and fallback to latin-1."""
    try:
        with open(path, "r", encoding=encoding, errors="strict") as f:
            return f.read()
    except Exception:
        with open(path, "r", encoding="latin-1", errors="replace") as f:
            return f.read()

def detect_crud_counts(text):
    """Return dict with counts for each CRUD category and total."""
    counts = {"Create":0, "Read":0, "Update":0, "Delete":0}
    total = 0
    if not text:
        return counts, total
    for k, patt in CRUD_PATTERNS.items():
        found = patt.findall(text)
        counts[k] = len(found)
        total += len(found)
    return counts, total

def previous_month_date_range(now=None):
    """Return (start_dt, end_dt) in epoch seconds for previous month (local time)."""
    if now is None:
        now = datetime.now()
    first_of_this_month = datetime(now.year, now.month, 1)
    last_day_prev_month = first_of_this_month - timedelta(days=1)
    start_prev = datetime(last_day_prev_month.year, last_day_prev_month.month, 1)
    # end is end of that month (23:59:59)
    end_prev = datetime(last_day_prev_month.year, last_day_prev_month.month, last_day_prev_month.day, 23, 59, 59)
    return start_prev.timestamp(), end_prev.timestamp()

# --------------------------
# Scanner Worker (Thread)
# --------------------------

class ScannerThread(threading.Thread):
    """
    Thread that scans folder and processes supported files.
    Communicates with main thread via queues:
      - progress_q: sends dicts for table insertion (one per file)
      - log_q: sends log messages for real-time logging
      - stats_q: sends updated stats periodically (or at end)
    """
    def __init__(self, folder, only_previous_month, progress_q, log_q, stats_q, stop_event):
        super().__init__(daemon=True)
        self.folder = Path(folder)
        self.only_previous_month = only_previous_month
        self.progress_q = progress_q
        self.log_q = log_q
        self.stats_q = stats_q
        self.stop_event = stop_event
        # Stats
        self.total_files = 0
        self.total_crud_ops = 0
        self.create_count = 0
        self.read_count = 0
        self.update_count = 0
        self.delete_count = 0

    def log(self, level, message):
        # push tuple: (level, message, timestamp)
        self.log_q.put({"level": level, "message": message, "ts": time.time()})

    def run(self):
        try:
            if not self.folder.exists() or not self.folder.is_dir():
                self.log("ERROR", f"Selected folder does not exist or is not a directory: {self.folder}")
                return

            self.log("INFO", f"Starting scan in: {self.folder}")
            start_filter, end_filter = None, None
            if self.only_previous_month:
                start_filter, end_filter = previous_month_date_range()
                s_str = format_ts(start_filter)
                e_str = format_ts(end_filter)
                self.log("INFO", f"Filtering files modified between {s_str} and {e_str}")

            # Walk directory
            file_count = 0
            for root, dirs, files in os.walk(self.folder):
                if self.stop_event.is_set():
                    self.log("WARNING", "Scan stopped by user.")
                    break
                for fname in files:
                    if self.stop_event.is_set():
                        break
                    file_path = Path(root) / fname
                    ext = file_path.suffix.lower()
                    if ext not in SUPPORTED_EXTS:
                        # skip unsupported files quickly
                        continue

                    try:
                        mtime = file_path.stat().st_mtime
                    except Exception as e:
                        self.log("ERROR", f"Could not stat file {file_path}: {e}")
                        continue

                    if self.only_previous_month and not (start_filter <= mtime <= end_filter):
                        # skip this file
                        continue

                    file_count += 1
                    # Process file
                    try:
                        result = self.process_file(file_path)
                        if result:
                            self.progress_q.put(result)
                    except Exception as e:
                        tb = traceback.format_exc()
                        self.log("ERROR", f"Failed processing file {file_path}: {e}\n{tb}")

                    # periodically send stats
                    if file_count % 5 == 0:
                        self.stats_q.put(self.current_stats_dict())

            # final stats push
            self.stats_q.put(self.current_stats_dict())
            self.log("SUCCESS", f"Scan completed. Files scanned: {file_count}")
        except Exception as e:
            tb = traceback.format_exc()
            self.log("ERROR", f"Scanner thread failed: {e}\n{tb}")

    def current_stats_dict(self):
        return {
            "total_files_scanned": self.total_files,
            "total_crud_ops": self.total_crud_ops,
            "Create": self.create_count,
            "Read": self.read_count,
            "Update": self.update_count,
            "Delete": self.delete_count,
        }

    def process_file(self, file_path: Path):
        """
        Extract text, compute hash, detect CRUD keywords, return a dictionary with results.
        """
        self.log("INFO", f"Processing: {file_path}")
        file_info = {}
        try:
            text = ""
            ext = file_path.suffix.lower()
            if ext == ".pdf":
                try:
                    text = extract_text_from_pdf(str(file_path))
                except Exception as e:
                    self.log("WARNING", f"PyPDF2 failed to extract text from {file_path}: {e}. Trying fallback binary read.")
                    # fallback to empty string
                    text = ""
            elif ext == ".docx":
                try:
                    text = extract_text_from_docx(str(file_path))
                except Exception as e:
                    self.log("WARNING", f"python-docx failed to read {file_path}: {e}")
                    text = ""
            elif ext == ".txt":
                try:
                    text = extract_text_from_txt(str(file_path))
                except Exception as e:
                    self.log("WARNING", f"Failed reading text file {file_path}: {e}")
                    text = ""
            else:
                # unsupported but we filtered earlier
                text = ""

            # Get CRUD counts
            counts, total = detect_crud_counts(text)

            # Hash
            try:
                hsh = sha256_of_file(str(file_path))
            except Exception as e:
                self.log("WARNING", f"Could not compute hash for {file_path}: {e}")
                hsh = ""

            st = file_path.stat()
            size = st.st_size
            # Build result
            file_info = {
                "path": str(file_path),
                "name": file_path.name,
                "ext": ext,
                "size_bytes": size,
                "size_hr": human_readable_size(size),
                "modified_ts": st.st_mtime,
                "created_ts": getattr(st, "st_ctime", st.st_mtime),
                "sha256": hsh,
                "crud_total": total,
                "Create": counts.get("Create", 0),
                "Read": counts.get("Read", 0),
                "Update": counts.get("Update", 0),
                "Delete": counts.get("Delete", 0),
                # Keep a short snippet for details view
                "snippet": (text[:1500] + "...") if text and len(text) > 1500 else (text or ""),
            }

            # update running stats
            self.total_files += 1
            self.total_crud_ops += total
            self.create_count += file_info["Create"]
            self.read_count += file_info["Read"]
            self.update_count += file_info["Update"]
            self.delete_count += file_info["Delete"]

            self.log("DEBUG", f"Counts for {file_path.name}: Create={file_info['Create']} Read={file_info['Read']} Update={file_info['Update']} Delete={file_info['Delete']}")

            return file_info
        except Exception as e:
            tb = traceback.format_exc()
            self.log("ERROR", f"Error processing file {file_path}: {e}\n{tb}")
            return None

# --------------------------
# Tkinter Application
# --------------------------

class CrudScannerApp:
    def __init__(self, root):
        self.root = root
        root.title("CRUD Document Scanner")
        root.geometry("1100x700")
        # icon? skip for portability

        # Queues and stop event for thread communication
        self.progress_q = queue.Queue()
        self.log_q = queue.Queue()
        self.stats_q = queue.Queue()
        self.stop_event = threading.Event()
        self.scanner_thread = None

        # Data store for results (list of dicts)
        self.results = []  # each item is file_info dict
        # Map from tree item to result index
        self.tree_item_map = {}

        self.create_widgets()
        self.setup_periodic_checks()

    def create_widgets(self):
        # Top frame for controls and status
        top_frame = ttk.Frame(self.root)
        top_frame.pack(side="top", fill="x", padx=6, pady=6)

        folder_lbl = ttk.Label(top_frame, text="Folder:")
        folder_lbl.grid(row=0, column=0, sticky="w")

        self.folder_var = tk.StringVar()
        self.folder_entry = ttk.Entry(top_frame, textvariable=self.folder_var, width=70)
        self.folder_entry.grid(row=0, column=1, padx=4, sticky="w")

        browse_btn = ttk.Button(top_frame, text="Browse...", command=self.browse_folder)
        browse_btn.grid(row=0, column=2, padx=4)

        self.only_prev_var = tk.BooleanVar(value=False)
        prev_chk = ttk.Checkbutton(top_frame, text="Only previous month modified files", variable=self.only_prev_var)
        prev_chk.grid(row=0, column=3, padx=8)

        scan_btn = ttk.Button(top_frame, text="Start Scan", command=self.start_scan)
        scan_btn.grid(row=0, column=4, padx=4)

        stop_btn = ttk.Button(top_frame, text="Stop Scan", command=self.stop_scan)
        stop_btn.grid(row=0, column=5, padx=4)

        clear_btn = ttk.Button(top_frame, text="Clear Results", command=self.clear_results)
        clear_btn.grid(row=0, column=6, padx=4)

        export_frame = ttk.Frame(self.root)
        export_frame.pack(side="top", fill="x", padx=6, pady=2)

        export_lbl = ttk.Label(export_frame, text="Export:")
        export_lbl.pack(side="left")

        export_json_btn = ttk.Button(export_frame, text="Export JSON", command=lambda: self.export_results("json"))
        export_json_btn.pack(side="left", padx=6)

        export_csv_btn = ttk.Button(export_frame, text="Export CSV", command=lambda: self.export_results("csv"))
        export_csv_btn.pack(side="left", padx=6)

        export_html_btn = ttk.Button(export_frame, text="Export HTML", command=lambda: self.export_results("html"))
        export_html_btn.pack(side="left", padx=6)

        # Status panel
        status_frame = ttk.Frame(self.root)
        status_frame.pack(side="top", fill="x", padx=6, pady=6)

        self.status_vars = {
            "total_files": tk.StringVar(value="0"),
            "total_crud_ops": tk.StringVar(value="0"),
            "Create": tk.StringVar(value="0"),
            "Read": tk.StringVar(value="0"),
            "Update": tk.StringVar(value="0"),
            "Delete": tk.StringVar(value="0"),
        }
        # Layout status labels
        ttk.Label(status_frame, text="Total Files Scanned:").grid(row=0, column=0, sticky="w")
        ttk.Label(status_frame, textvariable=self.status_vars["total_files"]).grid(row=0, column=1, sticky="w", padx=6)
        ttk.Label(status_frame, text="Total CRUD Ops:").grid(row=0, column=2, sticky="w")
        ttk.Label(status_frame, textvariable=self.status_vars["total_crud_ops"]).grid(row=0, column=3, sticky="w", padx=6)

        ttk.Label(status_frame, text="Create:").grid(row=0, column=4, sticky="w")
        ttk.Label(status_frame, textvariable=self.status_vars["Create"]).grid(row=0, column=5, sticky="w", padx=6)

        ttk.Label(status_frame, text="Read:").grid(row=0, column=6, sticky="w")
        ttk.Label(status_frame, textvariable=self.status_vars["Read"]).grid(row=0, column=7, sticky="w", padx=6)

        ttk.Label(status_frame, text="Update:").grid(row=0, column=8, sticky="w")
        ttk.Label(status_frame, textvariable=self.status_vars["Update"]).grid(row=0, column=9, sticky="w", padx=6)

        ttk.Label(status_frame, text="Delete:").grid(row=0, column=10, sticky="w")
        ttk.Label(status_frame, textvariable=self.status_vars["Delete"]).grid(row=0, column=11, sticky="w", padx=6)

        # Notebook with three tabs
        notebook = ttk.Notebook(self.root)
        notebook.pack(side="top", fill="both", expand=True, padx=6, pady=6)

        # Tab 1: Results Table
        self.tab_results = ttk.Frame(notebook)
        notebook.add(self.tab_results, text="Results Table")

        # Table
        cols = ["name", "ext", "size_hr", "modified", "created", "sha256", "crud_total", "Create", "Read", "Update", "Delete", "path"]
        col_headers = {
            "name": "Filename",
            "ext": "Type",
            "size_hr": "Size",
            "modified": "Modified",
            "created": "Created",
            "sha256": "SHA256",
            "crud_total": "CRUD Count",
            "Create": "Create",
            "Read": "Read",
            "Update": "Update",
            "Delete": "Delete",
            "path": "Full Path",
        }
        self.tree = ttk.Treeview(self.tab_results, columns=cols, show="headings", selectmode="browse")
        for c in cols:
            self.tree.heading(c, text=col_headers[c], command=lambda _c=c: self.treeview_sort_column(_c, False))
            # set column widths
            if c == "name": self.tree.column(c, width=220, anchor="w")
            elif c == "path": self.tree.column(c, width=350, anchor="w")
            elif c == "sha256": self.tree.column(c, width=280, anchor="w")
            elif c in ("crud_total","Create","Read","Update","Delete"): self.tree.column(c, width=80, anchor="center")
            else: self.tree.column(c, width=110, anchor="w")
        self.tree.pack(side="left", fill="both", expand=True)

        # Bind selection
        self.tree.bind("<<TreeviewSelect>>", self.on_tree_select)

        # Add scrollbar
        vsb = ttk.Scrollbar(self.tab_results, orient="vertical", command=self.tree.yview)
        vsb.pack(side="right", fill="y")
        self.tree.configure(yscrollcommand=vsb.set)

        # Tab 2: CRUD Details
        self.tab_details = ttk.Frame(notebook)
        notebook.add(self.tab_details, text="CRUD Details")

        details_lbl = ttk.Label(self.tab_details, text="Select a file in Results to view details")
        details_lbl.pack(side="top", anchor="w", padx=6, pady=6)
        self.details_text = tk.Text(self.tab_details, wrap="word")
        self.details_text.pack(side="top", fill="both", expand=True, padx=6, pady=6)

        # Tab 3: Logs
        self.tab_logs = ttk.Frame(notebook)
        notebook.add(self.tab_logs, text="Logs")

        # Log Text widget with color tags
        log_frame = ttk.Frame(self.tab_logs)
        log_frame.pack(side="top", fill="both", expand=True, padx=6, pady=6)
        self.log_text = tk.Text(log_frame, wrap="word", height=12)
        self.log_text.pack(side="left", fill="both", expand=True)
        log_vsb = ttk.Scrollbar(log_frame, orient="vertical", command=self.log_text.yview)
        log_vsb.pack(side="right", fill="y")
        self.log_text.configure(yscrollcommand=log_vsb.set)
        # Configure tags
        for tag, cfg in LOG_LEVEL_TAGS.items():
            self.log_text.tag_configure(tag, **cfg)

        # Bottom quick-actions
        bottom_frame = ttk.Frame(self.root)
        bottom_frame.pack(side="bottom", fill="x", padx=6, pady=6)

        btn_view_file = ttk.Button(bottom_frame, text="Open Selected File", command=self.open_selected_file)
        btn_view_file.pack(side="left", padx=6)

        btn_show_snippet = ttk.Button(bottom_frame, text="Show Snippet", command=self.show_snippet)
        btn_show_snippet.pack(side="left", padx=6)

        btn_export_selected = ttk.Button(bottom_frame, text="Export Selected (JSON)", command=lambda: self.export_results("json", selected_only=True))
        btn_export_selected.pack(side="right", padx=6)

    # -----------------------
    # Folder browsing & scan
    # -----------------------
    def browse_folder(self):
        folder = filedialog.askdirectory()
        if folder:
            self.folder_var.set(folder)

    def start_scan(self):
        folder = self.folder_var.get().strip()
        if not folder:
            messagebox.showwarning("No folder", "Please select a folder to scan.")
            return
        if not os.path.isdir(folder):
            messagebox.showerror("Invalid folder", f"The folder does not exist: {folder}")
            return
        # clear previous stop event and results?
        if self.scanner_thread and self.scanner_thread.is_alive():
            messagebox.showwarning("Scan running", "A scan is already running. Please stop it before starting a new one.")
            return
        # Clear stop flag
        self.stop_event.clear()
        # Start scanner thread
        self.scanner_thread = ScannerThread(
            folder=folder,
            only_previous_month=self.only_prev_var.get(),
            progress_q=self.progress_q,
            log_q=self.log_q,
            stats_q=self.stats_q,
            stop_event=self.stop_event
        )
        # Reset status
        self.append_log("INFO", f"Starting scanner for folder: {folder}")
        self.scanner_thread.start()

    def stop_scan(self):
        if self.scanner_thread and self.scanner_thread.is_alive():
            self.stop_event.set()
            self.append_log("WARNING", "Stop requested. Waiting for thread to exit...")
        else:
            self.append_log("INFO", "No active scan thread to stop.")

    def clear_results(self):
        self.results.clear()
        for k in list(self.tree.get_children()):
            self.tree.delete(k)
        self.tree_item_map.clear()
        # reset stats
        for v in self.status_vars.values():
            v.set("0")
        self.append_log("INFO", "Results cleared.")

    # -----------------------
    # Periodic checks (queues)
    # -----------------------
    def setup_periodic_checks(self):
        # Check queues every 200ms
        self.root.after(200, self.check_queues)

    def check_queues(self):
        # Progress items (results)
        try:
            while True:
                item = self.progress_q.get_nowait()
                # Insert into results store and table
                self.add_result(item)
        except queue.Empty:
            pass

        # Stats updates
        try:
            while True:
                s = self.stats_q.get_nowait()
                self.update_stats(s)
        except queue.Empty:
            pass

        # Logs
        try:
            while True:
                lg = self.log_q.get_nowait()
                self.append_log(lg.get("level", "INFO"), lg.get("message", ""), ts=lg.get("ts"))
        except queue.Empty:
            pass

        # Re-schedule
        self.root.after(200, self.check_queues)

    # -----------------------
    # Logs
    # -----------------------
    def append_log(self, level, message, ts=None):
        if ts is None:
            ts = time.time()
        ts_str = datetime.fromtimestamp(ts).strftime("%Y-%m-%d %H:%M:%S")
        line = f"[{ts_str}] [{level}] {message}\n"
        try:
            self.log_text.insert("end", line, level if level in LOG_LEVEL_TAGS else "INFO")
            self.log_text.see("end")
        except Exception:
            # last-resort: append without tags
            self.log_text.insert("end", line)
            self.log_text.see("end")

    # -----------------------
    # Add results & table handling
    # -----------------------
    def add_result(self, item):
        """
        item expected to contain keys:
         name, ext, size_hr, modified_ts, created_ts, sha256, crud_total, Create, Read, Update, Delete, path, snippet
        """
        # Normalize keys that are named differently
        row = {
            "name": item.get("name", ""),
            "ext": item.get("ext", ""),
            "size_hr": item.get("size_hr", human_readable_size(item.get("size_bytes", 0))),
            "modified": format_ts(item.get("modified_ts", 0)),
            "created": format_ts(item.get("created_ts", 0)),
            "sha256": item.get("sha256", ""),
            "crud_total": item.get("crud_total", 0),
            "Create": item.get("Create", 0),
            "Read": item.get("Read", 0),
            "Update": item.get("Update", 0),
            "Delete": item.get("Delete", 0),
            "path": item.get("path", ""),
            "snippet": item.get("snippet", ""),
        }
        # Save underlying dict
        idx = len(self.results)
        self.results.append(item)
        values = [row[k] for k in ("name","ext","size_hr","modified","created","sha256","crud_total","Create","Read","Update","Delete","path")]
        tree_id = self.tree.insert("", "end", values=values)
        self.tree_item_map[tree_id] = idx

        # Update minimal stats in UI
        # (detailed stats are pushed by stats_q but we can incrementally update simple counts here)
        cur_total_files = int(self.status_vars["total_files"].get())
        self.status_vars["total_files"].set(str(cur_total_files + 1))
        cur_total_crud = int(self.status_vars["total_crud_ops"].get())
        self.status_vars["total_crud_ops"].set(str(cur_total_crud + row["crud_total"]))
        # update per-op
        self.status_vars["Create"].set(str(int(self.status_vars["Create"].get()) + int(row["Create"])))
        self.status_vars["Read"].set(str(int(self.status_vars["Read"].get()) + int(row["Read"])))
        self.status_vars["Update"].set(str(int(self.status_vars["Update"].get()) + int(row["Update"])))
        self.status_vars["Delete"].set(str(int(self.status_vars["Delete"].get()) + int(row["Delete"])))

    def update_stats(self, sdict):
        # Accepts dict keys as in scanner.current_stats_dict()
        if not sdict:
            return
        try:
            self.status_vars["total_files"].set(str(sdict.get("total_files_scanned", self.status_vars["total_files"].get())))
            self.status_vars["total_crud_ops"].set(str(sdict.get("total_crud_ops", self.status_vars["total_crud_ops"].get())))
            self.status_vars["Create"].set(str(sdict.get("Create", self.status_vars["Create"].get())))
            self.status_vars["Read"].set(str(sdict.get("Read", self.status_vars["Read"].get())))
            self.status_vars["Update"].set(str(sdict.get("Update", self.status_vars["Update"].get())))
            self.status_vars["Delete"].set(str(sdict.get("Delete", self.status_vars["Delete"].get())))
        except Exception:
            # ignore stats update errors
            pass

    def treeview_sort_column(self, col, reverse):
        """Sort tree contents by given column. Handles numeric vs string where possible."""
        # Get data
        data = [(self.tree.set(k, col), k) for k in self.tree.get_children('')]
        # Try to convert to number
        def try_num(v):
            try:
                # Remove commas and percent signs
                v2 = v.replace(",", "").replace("%","")
                # Try float
                return float(v2)
            except Exception:
                return v.lower() if isinstance(v, str) else v
        data.sort(key=lambda t: try_num(t[0]), reverse=reverse)
        # Rearrange items in sorted order
        for index, (val, k) in enumerate(data):
            self.tree.move(k, '', index)
        # Reverse next time
        self.tree.heading(col, command=lambda: self.treeview_sort_column(col, not reverse))

    # -----------------------
    # Selection & details
    # -----------------------
    def on_tree_select(self, event):
        sel = self.tree.selection()
        if not sel:
            return
        tid = sel[0]
        idx = self.tree_item_map.get(tid)
        if idx is None:
            return
        item = self.results[idx]
        self.show_details(item)

    def show_details(self, item):
        self.details_text.delete("1.0", "end")
        header = f"File: {item.get('name')}\nPath: {item.get('path')}\nType: {item.get('ext')}\nSize: {item.get('size_hr')}\nModified: {format_ts(item.get('modified_ts'))}\nCreated: {format_ts(item.get('created_ts'))}\nSHA256: {item.get('sha256')}\n\nCRUD Counts: Total={item.get('crud_total')} Create={item.get('Create')} Read={item.get('Read')} Update={item.get('Update')} Delete={item.get('Delete')}\n\n--- Snippet ---\n"
        self.details_text.insert("end", header)
        # Print a sanitized snippet (avoid binary)
        snippet = item.get("snippet", "")
        try:
            self.details_text.insert("end", snippet)
        except Exception:
            # fallback
            self.details_text.insert("end", repr(snippet))
        self.details_text.see("1.0")

    def open_selected_file(self):
        sel = self.tree.selection()
        if not sel:
            messagebox.showinfo("No selection", "Please select a file in the Results table.")
            return
        idx = self.tree_item_map.get(sel[0])
        if idx is None:
            return
        path = self.results[idx].get("path")
        if not path:
            messagebox.showerror("No path", "Selected item has no path information.")
            return
        try:
            if sys.platform.startswith("darwin"):
                os.system(f'open "{path}"')
            elif os.name == "nt":
                os.startfile(path)
            else:
                # Linux
                os.system(f'xdg-open "{path}" &')
        except Exception as e:
            messagebox.showerror("Open failed", f"Could not open file: {e}")

    def show_snippet(self):
        sel = self.tree.selection()
        if not sel:
            messagebox.showinfo("No selection", "Please select a file in the Results table.")
            return
        idx = self.tree_item_map.get(sel[0])
        if idx is None:
            return
        snippet = self.results[idx].get("snippet", "")
        win = tk.Toplevel(self.root)
        win.title(f"Snippet: {self.results[idx].get('name')}")
        txt = tk.Text(win, wrap="word")
        txt.pack(fill="both", expand=True)
        txt.insert("end", snippet or "[No snippet available]")

    # -----------------------
    # Export functionality
    # -----------------------
    def export_results(self, fmt, selected_only=False):
        """
        fmt: 'json', 'csv', 'html'
        If selected_only is True, export only currently selected item, else all results.
        """
        data = []
        if selected_only:
            sel = self.tree.selection()
            if not sel:
                messagebox.showinfo("No selection", "Please select a row to export.")
                return
            idx = self.tree_item_map.get(sel[0])
            if idx is None:
                messagebox.showerror("Error", "Could not determine selected row.")
                return
            data = [self.results[idx]]
        else:
            data = list(self.results)

        if not data:
            messagebox.showinfo("No data", "No results to export.")
            return

        # Ask save path
        if fmt == "json":
            p = filedialog.asksaveasfilename(defaultextension=".json", filetypes=[("JSON files","*.json"),("All files","*.*")])
            if not p:
                return
            try:
                with open(p, "w", encoding="utf-8") as f:
                    json.dump(data, f, ensure_ascii=False, indent=2)
                messagebox.showinfo("Exported", f"Exported {len(data)} result(s) to {p}")
                self.append_log("SUCCESS", f"Exported results to JSON: {p}")
            except Exception as e:
                self.append_log("ERROR", f"Failed to export JSON: {e}")
                messagebox.showerror("Export failed", f"Failed to export JSON: {e}")

        elif fmt == "csv":
            p = filedialog.asksaveasfilename(defaultextension=".csv", filetypes=[("CSV files","*.csv"),("All files","*.*")])
            if not p:
                return
            # determine header fields
            fieldnames = ["name","path","ext","size_bytes","size_hr","modified_ts","created_ts","sha256","crud_total","Create","Read","Update","Delete"]
            try:
                with open(p, "w", newline="", encoding="utf-8") as f:
                    writer = csv.DictWriter(f, fieldnames=fieldnames)
                    writer.writeheader()
                    for row in data:
                        # ensure keys exist
                        out = {k: row.get(k, "") for k in fieldnames}
                        writer.writerow(out)
                messagebox.showinfo("Exported", f"Exported {len(data)} result(s) to {p}")
                self.append_log("SUCCESS", f"Exported results to CSV: {p}")
            except Exception as e:
                self.append_log("ERROR", f"Failed to export CSV: {e}")
                messagebox.showerror("Export failed", f"Failed to export CSV: {e}")

        elif fmt == "html":
            p = filedialog.asksaveasfilename(defaultextension=".html", filetypes=[("HTML files","*.html"),("All files","*.*")])
            if not p:
                return
            try:
                html_rows = []
                for row in data:
                    html_rows.append("<tr>" + "".join([
                        f"<td>{html.escape(str(row.get('name','')))}</td>",
                        f"<td>{html.escape(str(row.get('ext','')))}</td>",
                        f"<td>{html.escape(str(row.get('size_hr','')))}</td>",
                        f"<td>{html.escape(format_ts(row.get('modified_ts',0)))}</td>",
                        f"<td>{html.escape(format_ts(row.get('created_ts',0)))}</td>",
                        f"<td>{html.escape(row.get('sha256',''))}</td>",
                        f"<td>{html.escape(str(row.get('crud_total','')))}</td>",
                        f"<td>{html.escape(str(row.get('Create','')))}</td>",
                        f"<td>{html.escape(str(row.get('Read','')))}</td>",
                        f"<td>{html.escape(str(row.get('Update','')))}</td>",
                        f"<td>{html.escape(str(row.get('Delete','')))}</td>",
                        f"<td>{html.escape(row.get('path',''))}</td>",
                    ]) + "</tr>")
                html_content = f"""<!doctype html>
<html>
<head><meta charset="utf-8"><title>CRUD Scanner Export</title>
<style>table{{border-collapse:collapse;width:100%}}th,td{{border:1px solid #ccc;padding:6px;text-align:left}}th{{background:#eee}}</style>
</head><body>
<h2>CRUD Scanner Export ({len(data)} results)</h2>
<table>
<thead><tr><th>Filename</th><th>Type</th><th>Size</th><th>Modified</th><th>Created</th><th>SHA256</th><th>CRUD Count</th><th>Create</th><th>Read</th><th>Update</th><th>Delete</th><th>Path</th></tr></thead>
<tbody>
{''.join(html_rows)}
</tbody></table>
</body></html>"""
                with open(p, "w", encoding="utf-8") as f:
                    f.write(html_content)
                messagebox.showinfo("Exported", f"Exported {len(data)} result(s) to {p}")
                self.append_log("SUCCESS", f"Exported results to HTML: {p}")
            except Exception as e:
                self.append_log("ERROR", f"Failed to export HTML: {e}")
                messagebox.showerror("Export failed", f"Failed to export HTML: {e}")

        else:
            messagebox.showerror("Unknown format", f"Unsupported export format: {fmt}")

# --------------------------
# Run Application
# --------------------------
def main():
    root = tk.Tk()
    app = CrudScannerApp(root)
    root.mainloop()

if __name__ == "__main__":
    main()
