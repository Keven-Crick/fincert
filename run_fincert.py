#!/usr/bin/env python3
"""Entry point. Usage: python3 -I -B run_fincert.py {selftest|run|verify} ... (Python 3.11+, stdlib only)."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fincert.cli import main  # noqa: E402

sys.exit(main())
