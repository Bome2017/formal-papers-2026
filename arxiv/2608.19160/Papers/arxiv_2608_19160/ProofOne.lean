module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Planat, Patrick Solé, "Second-Level
   Concavity of the Riemann Ξ Kernel", arXiv:2608.19160, https://arxiv.org/abs/2608.19160.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19160.Defs
public import Papers.arxiv_2608_19160.DirectTail
public import Papers.arxiv_2608_19160.LocalCertificate

import Mathlib.Tactic.NormNum

/-!
# Completion of Proof I (Direct Theta-Series Method)

This module joins the common local modular certificate (`LocalCertificate`) on `0 < t ≤ 0.022`
with the direct theta first-summand plus tail continuation (`DirectTail`) on `L = 4√t ≥ 0.5932`
(where `(0.5932 / 4)^2 = 0.02199289 < 0.022`) to obtain both unconditional positivity of the first
Laguerre expression `f(t) > 0` for all `t ≥ 0` and the first complete proof of the
Csordas--Dimitrov conjecture `(log f)''(t) < 0` for every `t > 0`.

## Main declarations

- `Papers.«arxiv-2608.19160».laguerreF_pos`: unconditional positivity `0 < laguerreF t` for all
  `t ≥ 0`.
- `Papers.«arxiv-2608.19160».firstLevelB0_pos`: unconditional positivity `0 < firstLevelB0 r` for
  all `r > 0`.
- `Papers.«arxiv-2608.19160».csordas_dimitrov_proofI`: Proof I of Theorem 1.1
  (`deriv (deriv (fun x ↦ Real.log (laguerreF x))) t < 0` for all `t > 0`).

## Source correspondence

- `csordas_dimitrov_arxiv.tex` (`arXiv:2608.19160`):
  - Section 4.3 ("Completion of Proof I") and Theorem 1.1 (`\label{thm:main}`, `\eqref{eq:CD}`):
    `csordas_dimitrov_proofI`, `laguerreF_pos`, `firstLevelB0_pos`.
-/

public section

namespace Papers.arxiv_2608_19160

/-- Unconditional positivity of the first Laguerre expression `f(t) = s'(t)^2 - s(t) s''(t)` for
all `t ≥ 0`, obtained by joining the local Taylor certificate on `[0, 0.022]` with the direct
theta-series lower bound on `[0.02199289, ∞)`. -/
theorem laguerreF_pos {t : ℝ} (ht : 0 ≤ t) : 0 < laguerreF t := by
  by_cases h : t ≤ 22 / 1000
  · exact local_certificate_laguerreF_pos ht h
  · push Not at h
    apply laguerreF_pos_of_ge_handoff
    have hgap : (5932 / 40000 : ℝ) ^ 2 ≤ 22 / 1000 := by norm_num
    linarith

/-- Unconditional positivity of the first-level log-concavity quantity `B_0(r) = r A_0'(r) - A_0(r)`
for all `r > 0`. -/
theorem firstLevelB0_pos {r : ℝ} (hr : 0 < r) : 0 < firstLevelB0 r :=
  (laguerreF_pos_iff_firstLevelB0_pos hr).mp (laguerreF_pos (sq_nonneg r))

/-- Proof I of the Csordas--Dimitrov conjecture: `(log f)''(t) < 0` for every `t > 0`, combining
the local Taylor certificate on `(0, 0.022]` with the direct first-summand-plus-tail proof on
`[0.02199289, ∞)`. -/
theorem csordas_dimitrov_proofI {t : ℝ} (ht : 0 < t) :
    deriv (deriv (fun x ↦ Real.log (laguerreF x))) t < 0 := by
  by_cases h : t ≤ 22 / 1000
  · exact local_certificate_main ht h
  · push Not at h
    apply deriv_deriv_log_laguerreF_neg_of_ge_handoff
    have hgap : (5932 / 40000 : ℝ) ^ 2 ≤ 22 / 1000 := by norm_num
    linarith

end Papers.arxiv_2608_19160
