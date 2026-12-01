#!/usr/bin/env python3
"""Independent exact-integer computation for oeis-a000079.R1.H4.R1.H1.

Read the residue list and hailstone definition from adjacent upstream sources.
Write only this script's directory. No third-party packages or Lean execution.
This is a reproducible computation, not a Lean proof or a Lean parser.
"""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parent
MODULUS = 8192
CONTRACTION_NUMERATOR = 6561
STEP_LIMIT = 1000
TARGET = "oeis-a000079.R1.H4.R1.H1"
REDUCTION = ROOT / "../upstream/reductions/oeis-a000079.R1.H4.R1.lean"
STATEMENT = ROOT / "../upstream/statements/oeis-a000079.lean"
REPORT_PATH = ROOT / "a000079_h1_results.json"
README_PATH = ROOT / "README.md"
SAMPLE_T = tuple(range(256)) + (8191, 8192, 8193, 10**6, 2**64, 2**128 + 17)
LIST_PATTERN = re.compile(r"\(\[([\d,\s]+)\]\s*:\s*List\s+ℕ\)")


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def read_inputs() -> tuple[list[int], dict]:
    reduction_bytes = REDUCTION.read_bytes()
    statement_bytes = STATEMENT.read_bytes()
    reduction = reduction_bytes.decode("utf-8-sig")
    statement = statement_bytes.decode("utf-8-sig")
    h1 = re.search(
        r"^def H1\s*:\s*Prop\s*:=\s*(.*?)(?=^def H2\s*:\s*Prop\s*:=)",
        reduction,
        re.MULTILINE | re.DOTALL,
    )
    if h1 is None:
        raise ValueError("Cannot isolate H1 in the specified reduction source.")
    lists = LIST_PATTERN.findall(h1.group(1))
    if len(lists) != 1:
        raise ValueError("H1 must contain exactly one explicit natural-number list.")
    residues = [int(part.strip()) for part in lists[0].split(",")]
    if len(residues) != 70 or len(set(residues)) != 70:
        raise ValueError("Expected exactly 70 distinct H1 residues.")
    if not all(2 <= r < MODULUS for r in residues):
        raise ValueError("Residues must satisfy 2 <= r < 8192.")
    if not re.search(r"n\s*%\s*8192\s*∈", h1.group(1)):
        raise ValueError("H1 no longer uses membership modulo 8192.")
    allowed_mod256 = sorted(
        {int(x) for x in re.findall(r"n\s*%\s*256\s*=\s*(\d+)", h1.group(1))}
    )
    if not allowed_mod256 or not all(r % 256 in allowed_mod256 for r in residues):
        raise ValueError("A residue does not satisfy H1's modulo-256 premise.")
    all_lists = [
        [int(part.strip()) for part in values.split(",")]
        for values in LIST_PATTERN.findall(reduction)
    ]
    if len(all_lists) != 3 or any(values != residues for values in all_lists):
        raise ValueError("The three source residue lists no longer agree.")
    definition_pattern = (
        r"def\s+hailstoneStep\s*\(n\s*:\s*ℕ\)\s*:\s*ℕ\s*:=\s*"
        r"if\s+n\s*%\s*2\s*=\s*0\s+then\s+n\s*/\s*2\s+"
        r"else\s+3\s*\*\s*n\s*\+\s*1"
    )
    definition = re.search(definition_pattern, statement)
    if definition is None:
        raise ValueError("The source hailstoneStep definition differs from the model.")
    provenance = {
        "reduction": {
            "relative_path": REDUCTION.relative_to(ROOT).as_posix(),
            "sha256": sha256(reduction_bytes),
            "h1_list_count": len(residues),
            "all_three_source_lists_agree": True,
            "allowed_mod256_residues": allowed_mod256,
            "all_residues_satisfy_mod256_premise": True,
        },
        "statement": {
            "relative_path": STATEMENT.relative_to(ROOT).as_posix(),
            "sha256": sha256(statement_bytes),
            "matched_definition": " ".join(definition.group(0).split()),
        },
        "computation_script": {
            "relative_path": Path(__file__).name,
            "sha256": sha256(Path(__file__).read_bytes()),
        },
    }
    return residues, provenance


def hailstone_step(n: int) -> int:
    """Direct scalar iteration, independent of the affine recurrence."""
    if n % 2 == 0:
        return n // 2
    return 3 * n + 1


def trace_family(r: int) -> dict:
    a, b = MODULUS, r
    odd_steps = halving_steps = 0
    states: list[dict] = []
    prefix_violations: list[dict] = []
    parity_violations: list[dict] = []
    coefficient_identity_violations: list[dict] = []
    failure = None
    reached_descent = False

    for k in range(STEP_LIMIT + 1):
        descent = a <= MODULUS and b < r
        known_parity = a % 2 == 0
        coefficient_ok = a >= MODULUS
        constant_ok = b >= r
        state = {
            "k": k,
            "a": a,
            "b": b,
            "odd_steps": odd_steps,
            "halving_steps": halving_steps,
            "a_mod_2": a % 2,
            "b_mod_2": b % 2,
            "value_parity_independent_of_t": known_parity,
            "a_ge_8192": coefficient_ok,
            "b_ge_r": constant_ok,
            "uniform_descent_condition": descent,
        }
        states.append(state)
        if a * 2**halving_steps != MODULUS * 3**odd_steps:
            coefficient_identity_violations.append({"k": k, "a": a, "b": b})

        if descent:
            state["next_action"] = "stop_at_descent"
            reached_descent = True
            break

        if not (coefficient_ok and constant_ok):
            prefix_violations.append(
                {"k": k, "a": a, "b": b, "a_ge_8192": coefficient_ok, "b_ge_r": constant_ok}
            )
        if k == STEP_LIMIT:
            state["next_action"] = "step_limit_reached"
            failure = "step_limit_reached"
            break
        if not known_parity:
            state["next_action"] = "cannot_select_one_branch_for_all_t"
            parity_violations.append({"k": k, "a": a, "b": b})
            failure = "parity_depends_on_t_before_descent"
            break

        if b % 2 == 0:
            # Both a and b are even, so division is exact for every natural t.
            state["next_action"] = "halve"
            a, b = a // 2, b // 2
            halving_steps += 1
        else:
            state["next_action"] = "triple_plus_one"
            a, b = 3 * a, 3 * b + 1
            odd_steps += 1

    verified = (
        reached_descent
        and not prefix_violations
        and not parity_violations
        and not coefficient_identity_violations
    )
    last = states[-1]
    result = {
        "residue": r,
        "family": f"n = 8192*t + {r}, t >= 0 integer",
        "first_descent_k": last["k"] if verified else None,
        "terminal": {key: last[key] for key in ("k", "a", "b", "odd_steps", "halving_steps")},
        "verified_first_descent_for_all_natural_t": verified,
        "all_prior_a_ge_8192_and_b_ge_r": not prefix_violations,
        "all_executed_transition_parities_determined": not parity_violations,
        "coefficient_power_identity_ok": not coefficient_identity_violations,
        "prior_bound_violations": prefix_violations,
        "transition_parity_violations": parity_violations,
        "coefficient_identity_violations": coefficient_identity_violations,
        "failure": failure,
        "states": states,
    }
    if verified:
        slope = MODULUS * (a - CONTRACTION_NUMERATOR)
        intercept = MODULUS * b - CONTRACTION_NUMERATOR * r
        result["contraction"] = {
            "difference_expression": "8192*iterate - 6561*n = slope_in_t*t + intercept",
            "slope_in_t": slope,
            "intercept": intercept,
            "finite_C_exists_for_all_natural_t": slope <= 0,
            "minimum_integer_C_for_this_family": intercept if slope <= 0 else None,
            "minimum_nonnegative_integer_C_for_this_family": max(0, intercept) if slope <= 0 else None,
        }
    else:
        result["contraction"] = None
    return result


def direct_cross_check(family: dict) -> dict:
    """Evaluate all trace states on scalar orbits for independent sample t's."""
    state_comparisons = transition_checks = first_descent_checks = 0
    mismatches: list[dict] = []
    mismatch_count = 0

    def record(problem: dict) -> None:
        nonlocal mismatch_count
        mismatch_count += 1
        if len(mismatches) < 20:
            mismatches.append(problem)

    r = family["residue"]
    for t in SAMPLE_T:
        start = MODULUS * t + r
        value = start
        for index, state in enumerate(family["states"]):
            predicted = state["a"] * t + state["b"]
            state_comparisons += 1
            if value != predicted:
                record({"t": t, "k": index, "kind": "affine_value", "actual": value, "predicted": predicted})
            if family["verified_first_descent_for_all_natural_t"]:
                first_descent_checks += 1
                should_descend = index == family["first_descent_k"]
                if (value < start) != should_descend:
                    record({"t": t, "k": index, "kind": "first_descent", "value": value, "start": start})
            if index < len(family["states"]) - 1:
                transition_checks += 1
                expected_action = "halve" if value % 2 == 0 else "triple_plus_one"
                if state["next_action"] != expected_action:
                    record({"t": t, "k": index, "kind": "branch", "expected": expected_action})
                value = hailstone_step(value)

    return {
        "passed": mismatch_count == 0,
        "sample_count": len(SAMPLE_T),
        "state_comparisons": state_comparisons,
        "transition_checks": transition_checks,
        "first_descent_checks": first_descent_checks,
        "mismatch_count": mismatch_count,
        "first_twenty_mismatches": mismatches,
    }


def check_191(families: list[dict]) -> dict:
    value = 191
    values = [value]
    for _ in range(21):
        value = hailstone_step(value)
        values.append(value)
    row = next((item for item in families if item["residue"] == 191), None)
    first_descent = next((k for k, v in enumerate(values) if v < 191), None)
    no_earlier_descent = all(v >= 191 for v in values[:21])
    at_21_descends = values[21] < 191
    agrees = row is not None and [s["b"] for s in row["states"]] == values
    return {
        "n": 191,
        "trajectory_k0_through_k21": values,
        "all_k_lt_21_values_ge_191": no_earlier_descent,
        "minimum_value_over_k1_through_k20": min(values[1:21]),
        "value_at_k20": values[20],
        "value_at_k21": values[21],
        "k21_descends": at_21_descends,
        "first_descent_k": first_descent,
        "agrees_with_affine_trace_at_t0": agrees,
        "passed": no_earlier_descent and at_21_descends and agrees,
    }


def uniform_contraction(families: list[dict]) -> dict:
    result = {
        "inequality": "8192*hailstoneStep^[k(r)](n) <= 6561*n + C",
        "iterate_index": "k(r) is each residue family's first_descent_k; r = n % 8192",
        "domain": "r in the 70 H1 residues; n = 8192*t+r; t is any natural number including zero",
        "fixed_common_iteration_index_claimed": False,
        "difference_identity": "8192*(a*t+b)-6561*(8192*t+r) = 8192*(a-6561)*t + 8192*b-6561*r",
    }
    failures = [
        row["residue"]
        for row in families
        if row["contraction"] is None or not row["contraction"]["finite_C_exists_for_all_natural_t"]
    ]
    result["families_without_finite_verified_C"] = failures
    if failures:
        result.update({"verified": False, "minimum_integer_C": None, "minimum_nonnegative_integer_C": None})
        return result

    minimum_C = max(row["contraction"]["minimum_integer_C_for_this_family"] for row in families)
    witnesses = []
    for row in families:
        if row["contraction"]["intercept"] != minimum_C:
            continue
        terminal = row["terminal"]
        lhs = MODULUS * terminal["b"]
        rhs_without_C = CONTRACTION_NUMERATOR * row["residue"]
        witnesses.append({
            "residue": row["residue"],
            "t": 0,
            "n": row["residue"],
            "k": row["first_descent_k"],
            "iterate_value": terminal["b"],
            "lhs": lhs,
            "rhs_without_C": rhs_without_C,
            "difference": lhs - rhs_without_C,
            "C_minus_one_fails": lhs > rhs_without_C + minimum_C - 1,
            "equality_for_every_natural_t_in_this_family": row["contraction"]["slope_in_t"] == 0,
        })
    result.update({
        "verified": True,
        "maximum_terminal_a": max(row["terminal"]["a"] for row in families),
        "all_terminal_a_le_6561": True,
        "minimum_integer_C": minimum_C,
        "minimum_nonnegative_integer_C": max(0, minimum_C),
        "tight_witnesses": witnesses,
        "least_n_where_the_bound_alone_implies_strict_descent": minimum_C // (MODULUS - CONTRACTION_NUMERATOR) + 1,
        "minimality_scope": "The specified per-residue earliest-descent indices; no optimization over later iterates.",
    })
    return result


def build_report() -> dict:
    residues, provenance = read_inputs()
    families = [trace_family(r) for r in residues]
    for family in families:
        family["direct_scalar_cross_check"] = direct_cross_check(family)
    witness_191 = check_191(families)
    contraction = uniform_contraction(families)
    verified_rows = [row for row in families if row["verified_first_descent_for_all_natural_t"]]
    distribution = Counter(row["first_descent_k"] for row in verified_rows)
    coefficient_distribution = Counter(row["terminal"]["a"] for row in verified_rows)
    failed_residues = [
        row["residue"]
        for row in families
        if not row["verified_first_descent_for_all_natural_t"] or not row["direct_scalar_cross_check"]["passed"]
    ]
    prefix_violations = [
        {"residue": row["residue"], **item}
        for row in families for item in row["prior_bound_violations"]
    ]
    parity_violations = [
        {"residue": row["residue"], **item}
        for row in families for item in row["transition_parity_violations"]
    ]
    direct_checks = {
        key: sum(row["direct_scalar_cross_check"][key] for row in families)
        for key in ("state_comparisons", "transition_checks", "first_descent_checks", "mismatch_count")
    }
    return {
        "schema_version": 1,
        "target_step": TARGET,
        "evidence_kind": "independent exact-integer computation; NOT a Lean proof",
        "lean_executed": False,
        "sources": provenance,
        "parameters": {
            "modulus": MODULUS,
            "contraction_numerator": CONTRACTION_NUMERATOR,
            "step_limit": STEP_LIMIT,
            "map": "even n -> n//2; odd n -> 3*n+1",
            "iteration_convention": "Each branch application is one step; k=0 is the initial value.",
            "t_domain": "all natural numbers, including 0",
            "stop_condition": "a <= 8192 and b < r",
            "required_prefix_condition": "a >= 8192 and b >= r for every 0 <= j < k",
            "required_transition_parity": "a even; the parity of a*t+b is then b modulo 2",
        },
        "residues": residues,
        "summary": {
            "all_checks_passed": not failed_residues and witness_191["passed"] and contraction["verified"],
            "residue_count": len(residues),
            "verified_family_count": len(verified_rows),
            "failed_residues": failed_residues,
            "first_descent_k_distribution": dict(sorted(distribution.items())),
            "terminal_a_distribution": dict(sorted(coefficient_distribution.items())),
            "minimum_first_descent_k": min(distribution) if distribution else None,
            "maximum_first_descent_k": max(distribution) if distribution else None,
            "maximum_halving_steps_at_descent": max(row["terminal"]["halving_steps"] for row in families),
            "maximum_odd_steps_at_descent": max(row["terminal"]["odd_steps"] for row in families),
            "symbolic_transition_count": sum(len(row["states"]) - 1 for row in families),
            "prior_bound_violations": prefix_violations,
            "transition_parity_violations": parity_violations,
            "terminal_odd_coefficient_count": sum(row["terminal"]["a"] % 2 for row in families),
            "terminal_parity_note": "A terminal odd a is allowed: computation stops there and takes no further branch.",
            "source_comment_check": "The source's at-most-13 wording is not a bound on ordinary iterations; max ordinary k is 21, max halvings is 13.",
        },
        "direct_scalar_cross_check": {
            "role": "Independent finite sample check; does not establish an all-t statement by itself.",
            "sample_t_values": SAMPLE_T,
            "sample_count_per_family": len(SAMPLE_T),
            "total_orbits_checked": len(SAMPLE_T) * len(families),
            **direct_checks,
        },
        "n191_check": witness_191,
        "uniform_contraction": contraction,
        "families": families,
    }


def render_readme(report: dict) -> str:
    summary = report["summary"]
    if not summary["all_checks_passed"]:
        return (
            "# A000079 H1 独立计算：检查失败\n\n"
            "这是 Python 计算，不是 Lean 证明。完整轨迹及失败项见 `a000079_h1_results.json`。\n\n"
            f"失败余数：`{summary['failed_residues']}`。不得把本次结果当作已核实的统一结论。\n"
        )
    families = report["families"]
    groups = Counter(
        (row["first_descent_k"], row["terminal"]["a"], row["terminal"]["odd_steps"], row["terminal"]["halving_steps"])
        for row in families
    )
    table = "\n".join(
        f"| {k} | {count} | {a} | {odd} | {half} |"
        for (k, a, odd, half), count in sorted(groups.items())
    )
    direct = report["direct_scalar_cross_check"]
    contraction = report["uniform_contraction"]
    C = contraction["minimum_integer_C"]
    return f"""# A000079 H1 独立计算

目标：`{TARGET}`。**这是独立 Python 整数计算，不是 Lean 证明**；没有执行 Lean，也不涉及已有 PR 的修改或投稿。主代理仍须独立实现并验证 Lean 有界 soundness。

## 复现

在本目录运行（仅 Python 标准库，无需安装依赖）：

```powershell
& 'D:/Anaconda3/envs/selfcontrol/python.exe' -B ./verify_a000079_h1.py
& 'D:/Anaconda3/envs/selfcontrol/python.exe' -B ./verify_a000079_h1.py --check
```

第一条只写本目录的 `a000079_h1_results.json` 和 `README.md`；第二条重新计算并逐字节检查已有输出，不写文件。输出无时间戳；JSON 记录两个输入文件及脚本的 SHA-256。以脚本位置解析路径，不依赖启动目录。

## 输入与方法

直接提取 `../upstream/reductions/oeis-a000079.R1.H4.R1.lean` 的 H1 中 **70 个**互异余数，并检查该文件三处列表一致、模 256 前提成立。另读 `../upstream/statements/oeis-a000079.lean`，机械核对当前 `hailstoneStep` 定义：偶数除以 2，奇数乘 3 加 1；这不是通用 Lean 解析器。

对每个 `n=8192*t+r`（自然数 `t>=0`），从 `(a,b)=(8192,r)` 跟踪 `iterate=a*t+b`。每个实际执行的分支前 `a` 均为偶数，因此奇偶性由 `b` 决定；偶分支得到 `(a/2,b/2)`，奇分支得到 `(3a,3b+1)`。全部使用精确整数，无浮点数。

全部 {summary['symbolic_transition_count']} 次分支检查通过。每类在所有 `0<=j<k` 都满足 `a_j>=8192,b_j>=r`，到 `k` 满足 `a_k<=8192,b_k<r`。代入自然数 `t` 即给出此前不降、该步下降的符号计算依据，因此这里报告的是各族共同的**最早**下降步数。没有前缀下界或中途奇偶失败。{summary['terminal_odd_coefficient_count']} 类终点的 `a` 为奇数；终点不再执行分支，不要求终点之后的奇偶固定。

## 结果

| 最早普通步数 k | 类数 | 终点系数 a | 奇分支次数 | 除以 2 次数 |
|---:|---:|---:|---:|---:|
{table}

最大普通步数为 **{summary['maximum_first_descent_k']}**，最大除以 2 次数为 **{summary['maximum_halving_steps_at_descent']}**。源码注释的“至多 13”不能当作普通 `hailstoneStep` 迭代次数上界。每类的 `k,a,b`、常数 `C_r` 及逐步轨迹均在 JSON 的 `families` 中。

`n=191`：所有 `0<=k<21` 均不低于 191（`1<=k<=20` 的最小值为 {report['n191_check']['minimum_value_over_k1_through_k20']}），第 20 步为 {report['n191_check']['value_at_k20']}，第 21 步为 **{report['n191_check']['value_at_k21']}**。该族终点是 `6561*t+154`，故 21 的统一步数上界确实取到。

## 统一收缩常数

这里 `iterate = hailstoneStep^[k(r)](n)`，`k(r)` 是上表按余数选择的最早下降步数；不声称所有余数都取同一个迭代指数。计算恒等式为

```text
8192*iterate - 6561*n
  = 8192*(a-6561)*t + (8192*b-6561*r).
```

所有终点 `a<=6561`，故每类在 `t>=0` 的最大差值是 `C_r=8192*b-6561*r`。70 类的最大值给出最小整数（也为最小非负整数）**C={C}**：

```text
8192*hailstoneStep^[k(r)](n) <= 6561*n + {C}.
```

`r=1247,k=21,a=6561,b=1000` 达到等号：`8192*1000-6561*1247={C}`，且该族所有 `t>=0` 都达到等号，因此任何更小 C 均失败。最小性仅针对上述最早下降指数，未对更晚迭代做优化。

## 独立核对与限制

另以直接整数迭代交叉检查每族 {direct['sample_count_per_family']} 个 `t`（0 至 255、8191、8192、8193、10^6、2^64、2^128+17），共 {direct['total_orbits_checked']} 条轨道、{direct['state_comparisons']} 个状态，全部相符；另单独计算 `n=191` 的 0 至 21 步。有限抽样只是交叉核对，所有自然数 `t` 的依据是前述仿射条件。脚本、源码匹配和计算结果均未被 Lean 内核认证；结论范围只有指定 70 类，不是完整 Collatz 猜想的证明。
"""


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Recompute and compare both outputs without writing files.")
    args = parser.parse_args()
    report = build_report()
    outputs = {
        REPORT_PATH: json.dumps(report, ensure_ascii=False, indent=2) + "\n",
        README_PATH: render_readme(report),
    }
    if args.check:
        differences = [
            path.name for path, content in outputs.items()
            if not path.is_file() or path.read_bytes() != content.encode("utf-8")
        ]
        if differences:
            print("REPRODUCIBILITY CHECK FAILED: " + ", ".join(differences), file=sys.stderr)
            return 1
    else:
        for path, content in outputs.items():
            # No output paths can be supplied by callers, and both are local to scout.
            if path.resolve().parent != ROOT:
                raise ValueError("Refusing to write outside the script directory.")
            path.write_bytes(content.encode("utf-8"))

    print(json.dumps({
        "mode": "checked_existing_outputs" if args.check else "generated_outputs",
        "all_checks_passed": report["summary"]["all_checks_passed"],
        "families": report["summary"]["residue_count"],
        "first_descent_k_distribution": report["summary"]["first_descent_k_distribution"],
        "max_k": report["summary"]["maximum_first_descent_k"],
        "n191_first_descent_k": report["n191_check"]["first_descent_k"],
        "n191_value_at_k21": report["n191_check"]["value_at_k21"],
        "minimum_C": report["uniform_contraction"]["minimum_integer_C"],
        "prior_bound_violation_count": len(report["summary"]["prior_bound_violations"]),
        "transition_parity_violation_count": len(report["summary"]["transition_parity_violations"]),
        "direct_orbits_checked": report["direct_scalar_cross_check"]["total_orbits_checked"],
        "direct_mismatch_count": report["direct_scalar_cross_check"]["mismatch_count"],
        "outputs": [path.name for path in outputs],
    }, indent=2))
    return 0 if report["summary"]["all_checks_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
