"""Exact decimal I/O even when a common denominator exceeds the int/str limit.

Never change the interpreter-wide decimal conversion settings. Decimal(int)
and int(Decimal) are exact and do not round to the current decimal context.
"""

from __future__ import annotations

import json
from decimal import Decimal
from fractions import Fraction
from typing import Any


def integer(text: str) -> int:
    return int(text) if len(text) <= 600 else int(Decimal(text))


def ratio_text(x: Fraction) -> str:
    if max(x.numerator.bit_length(), x.denominator.bit_length()) <= 1900:
        return str(x)
    top = str(Decimal(x.numerator))
    return top if x.denominator == 1 else top + "/" + str(Decimal(x.denominator))


def _unique(pairs: list[tuple[str, Any]]) -> dict:
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"duplicate JSON key {key!r}")
        obj[key] = value
    return obj


def load_json(text: str) -> Any:
    return json.loads(text, parse_int=integer, parse_float=Decimal, object_pairs_hook=_unique)


def _compact(value: Any) -> str:
    if type(value) is int:
        return str(Decimal(value))
    if isinstance(value, (tuple, list)):
        return "[" + ",".join(map(_compact, value)) + "]"
    if isinstance(value, dict):
        return "{" + ",".join(json.dumps(k) + ":" + _compact(v) for k, v in value.items()) + "}"
    return json.dumps(value, ensure_ascii=False, allow_nan=False)


def dump_json(value: object) -> str:
    try:
        return json.dumps(value, ensure_ascii=False, indent=2, allow_nan=False) + "\n"
    except ValueError:
        # Reports contain only string keys, JSON scalars and acyclic sequences.
        return _compact(value) + "\n"
