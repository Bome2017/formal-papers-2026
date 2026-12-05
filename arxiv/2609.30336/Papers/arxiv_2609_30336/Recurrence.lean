module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyan Zhan, Mei Lu, and Xiamiao Zhao,
   "The second-order term for the largest r-fork-free families", arXiv:2609.30336 (v1),
   https://arxiv.org/abs/2609.30336. Original paper copyright (c) 2026 Yiyan Zhan, Mei Lu, and
   Xiamiao Zhao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2609_30336.BlockSums

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Tuple Recurrences and Asymptotic Block Estimates

This module develops the recursive tuple counting parameters, exact coefficient increment
identities, and asymptotic block estimates from Section 3 of Yiyan Zhan,
Mei Lu, and Xiamiao Zhao, *The second-order term for the largest $r$-fork-free families*
(`arXiv:2609.30336v1`):

1. **Tuple counting parameters and extension recurrences**: `forkTupleParams`, `forkTupleU`,
   `forkTupleV`, `forkTupleAlpha`, `forkTupleBeta`, `forkTupleCoeff`, and `forkRho` formalize
   $(u, v, \alpha, \beta)$, $c_{r, \tau}$, and $\rho_{r, \tau}(m, \beta)$ for finite block-size
   tuples $\boldsymbol{m}$ (including the empty tuple $\emptyset$), proving one-block and $s$-block
   extension recurrences and $c_{r, \tau}(\boldsymbol{m}') - c_{r, \tau}(\boldsymbol{m}) =
   (v - v')\,\rho_{r, \tau}(m, \beta)$.
2. **Asymptotic block estimates and $\beta$-drift bounds**: for fixed $r \ge 2$, as $m \to \infty$,
   $H_m / D_m - (r - 1) / m = O_r(m^{-2})$ (with explicit non-asymptotic bounds and eventual
   $2(r - 1) / m$ upper bound), $2^{-m} D_m \to 0$, and $0 < \beta - \beta' \le 2 m\,2^{-m} D_m$
   whenever $m \ge r$ and $2^{-m} D_m \le 1 / 2$.

## Main declarations

- `Papers.arxiv_2609_30336.forkTupleStep`, `Papers.arxiv_2609_30336.forkTupleParams`,
  `Papers.arxiv_2609_30336.forkTupleU`, `Papers.arxiv_2609_30336.forkTupleV`,
  `Papers.arxiv_2609_30336.forkTupleAlpha`, `Papers.arxiv_2609_30336.forkTupleBeta`,
  `Papers.arxiv_2609_30336.forkTupleCoeff`, `Papers.arxiv_2609_30336.forkRho`:
  recursive tuple parameters, second-order coefficient $c_{r, \tau}(\boldsymbol{m})$, and gain
  factor $\rho_{r, \tau}(m, \beta)$.
- `Papers.arxiv_2609_30336.forkTupleV_append_singleton`,
  `Papers.arxiv_2609_30336.forkTupleU_append_singleton`,
  `Papers.arxiv_2609_30336.forkTupleAlpha_append_singleton`,
  `Papers.arxiv_2609_30336.forkTupleBeta_append_singleton`,
  `Papers.arxiv_2609_30336.forkTupleCoeff_append_singleton`,
  `Papers.arxiv_2609_30336.forkTupleV_append_replicate`,
  `Papers.arxiv_2609_30336.forkTupleBeta_append_replicate`,
  `Papers.arxiv_2609_30336.forkTupleCoeff_append_replicate_sub_ge`:
  single-step and $s$-fold extension recurrences and coefficient increments.
- `Papers.arxiv_2609_30336.forkH_div_forkD_sub_isBigO`,
  `Papers.arxiv_2609_30336.eventually_forkH_div_forkD_le`,
  `Papers.arxiv_2609_30336.tendsto_two_inv_pow_mul_forkD`,
  `Papers.arxiv_2609_30336.forkTupleBeta_drift_bounds`:
  asymptotic block ratio, exponential decay of $2^{-m} D_m$, and $\beta$-drift bounds.

## Source correspondence

From `main.tex` (`arXiv:2609.30336v1`):

- `\label{eq:parameters}`, & `\label{eq:empty}`:
  `Papers.arxiv_2609_30336.forkTupleStep`, `Papers.arxiv_2609_30336.forkTupleParams`,
  `Papers.arxiv_2609_30336.forkTupleU`, `Papers.arxiv_2609_30336.forkTupleV`,
  `Papers.arxiv_2609_30336.forkTupleAlpha`, `Papers.arxiv_2609_30336.forkTupleBeta`,
  `Papers.arxiv_2609_30336.forkTupleCoeff`.
- `\label{lem:recurrence}`, &
  `\label{eq:rho}`: `Papers.arxiv_2609_30336.forkRho`,
  `Papers.arxiv_2609_30336.forkTupleV_append_singleton`,
  `Papers.arxiv_2609_30336.forkTupleU_append_singleton`,
  `Papers.arxiv_2609_30336.forkTupleAlpha_append_singleton`,
  `Papers.arxiv_2609_30336.forkTupleBeta_append_singleton`,
  `Papers.arxiv_2609_30336.forkTupleCoeff_append_singleton`.
- `\label{prop:estimates}`, & `\label{eq:beta-drift}`:
  `Papers.arxiv_2609_30336.abs_forkH_div_forkD_sub_le`,
  `Papers.arxiv_2609_30336.forkH_div_forkD_sub_isBigO`,
  `Papers.arxiv_2609_30336.eventually_forkH_div_forkD_le`,
  `Papers.arxiv_2609_30336.tendsto_two_inv_pow_mul_forkD`,
  `Papers.arxiv_2609_30336.forkTupleBeta_drift_bounds`.
- `\label{eq:step-gain}`: `Papers.arxiv_2609_30336.forkTupleV_append_replicate`,
  `Papers.arxiv_2609_30336.forkTupleBeta_append_replicate`,
  `Papers.arxiv_2609_30336.forkTupleCoeff_append_replicate_sub_ge`,
  `Papers.arxiv_2609_30336.abs_forkTupleBeta_append_replicate_sub_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_30336

open Finset

section TupleParameters

/-- Single-block recurrence transition mapping $(u, v, \alpha, \beta)$ along a block of size $k$. -/
noncomputable def forkTupleStep (r : ℕ) (p : ℝ × ℝ × ℝ × ℝ) (k : ℕ) : ℝ × ℝ × ℝ × ℝ :=
  (p.1 + p.2.1 * (2 : ℝ)⁻¹ ^ k * (forkH r k : ℝ),
   p.2.1 * (1 - (2 : ℝ)⁻¹ ^ k * (forkD r k : ℝ)),
   p.2.2.1 + p.2.1 * (2 : ℝ)⁻¹ ^ k * (p.2.2.2 * (forkH r k : ℝ) + (forkE r k : ℝ)),
   p.2.2.2 - (forkG r k : ℝ) / ((2 : ℝ) ^ k - (forkD r k : ℝ)))

/-- Definitional unfolding of `forkTupleStep`. -/
theorem forkTupleStep_def (r : ℕ) (p : ℝ × ℝ × ℝ × ℝ) (k : ℕ) :
    forkTupleStep r p k =
      (p.1 + p.2.1 * (2 : ℝ)⁻¹ ^ k * (forkH r k : ℝ),
       p.2.1 * (1 - (2 : ℝ)⁻¹ ^ k * (forkD r k : ℝ)),
       p.2.2.1 + p.2.1 * (2 : ℝ)⁻¹ ^ k * (p.2.2.2 * (forkH r k : ℝ) + (forkE r k : ℝ)),
       p.2.2.2 - (forkG r k : ℝ) / ((2 : ℝ) ^ k - (forkD r k : ℝ))) := by
  rw [forkTupleStep]

/-- Combined counting parameters $(u(\boldsymbol{m}), v(\boldsymbol{m}), \alpha(\boldsymbol{m}),
\beta(\boldsymbol{m}))$ of a finite block-size tuple $\boldsymbol{m}$, initialized at
$(0, 1, 0, 0)$ on the empty tuple. -/
noncomputable def forkTupleParams (r : ℕ) (m : List ℕ) : ℝ × ℝ × ℝ × ℝ :=
  m.foldl (forkTupleStep r) (0, 1, 0, 0)

/-- Definitional unfolding of `forkTupleParams`. -/
theorem forkTupleParams_def (r : ℕ) (m : List ℕ) :
    forkTupleParams r m = m.foldl (forkTupleStep r) (0, 1, 0, 0) := by
  rw [forkTupleParams]

/-- Empty-tuple counting parameters $(0, 1, 0, 0)$. -/
@[simp, grind =]
theorem forkTupleParams_nil (r : ℕ) : forkTupleParams r [] = (0, 1, 0, 0) := by
  rw [forkTupleParams_def, List.foldl_nil]

/-- Single-step recurrence for `forkTupleParams` upon appending `[k]`. -/
@[simp, grind =]
theorem forkTupleParams_append_singleton (r : ℕ) (m : List ℕ) (k : ℕ) :
    forkTupleParams r (m ++ [k]) = forkTupleStep r (forkTupleParams r m) k := by
  simp [forkTupleParams]

/-- Normalized $\mathcal{U}$-density parameter $u(\boldsymbol{m})$ of a block-size tuple. -/
noncomputable def forkTupleU (r : ℕ) (m : List ℕ) : ℝ :=
  (forkTupleParams r m).1

/-- Definitional unfolding of `forkTupleU`. -/
theorem forkTupleU_def (r : ℕ) (m : List ℕ) : forkTupleU r m = (forkTupleParams r m).1 := by
  rw [forkTupleU]

/-- Normalized $\mathcal{V}$-density parameter $v(\boldsymbol{m})$ of a block-size tuple. -/
noncomputable def forkTupleV (r : ℕ) (m : List ℕ) : ℝ :=
  (forkTupleParams r m).2.1

/-- Definitional unfolding of `forkTupleV`. -/
theorem forkTupleV_def (r : ℕ) (m : List ℕ) : forkTupleV r m = (forkTupleParams r m).2.1 := by
  rw [forkTupleV]

/-- Weighted $\mathcal{U}$-imbalance parameter $\alpha(\boldsymbol{m})$ of a block-size tuple. -/
noncomputable def forkTupleAlpha (r : ℕ) (m : List ℕ) : ℝ :=
  (forkTupleParams r m).2.2.1

/-- Definitional unfolding of `forkTupleAlpha`. -/
theorem forkTupleAlpha_def (r : ℕ) (m : List ℕ) :
    forkTupleAlpha r m = (forkTupleParams r m).2.2.1 := by
  rw [forkTupleAlpha]

/-- Average $\mathcal{V}$-imbalance parameter $\beta(\boldsymbol{m})$ of a block-size tuple. -/
noncomputable def forkTupleBeta (r : ℕ) (m : List ℕ) : ℝ :=
  (forkTupleParams r m).2.2.2

/-- Definitional unfolding of `forkTupleBeta`. -/
theorem forkTupleBeta_def (r : ℕ) (m : List ℕ) :
    forkTupleBeta r m = (forkTupleParams r m).2.2.2 := by
  rw [forkTupleBeta]

/-- Second-order coefficient $c_{r, \tau}(\boldsymbol{m}) = 2\alpha + 2(\tau - 1)u + (r - 1)v$. -/
noncomputable def forkTupleCoeff (r τ : ℕ) (m : List ℕ) : ℝ :=
  2 * forkTupleAlpha r m + 2 * ((τ : ℝ) - 1) * forkTupleU r m + ((r : ℝ) - 1) * forkTupleV r m

/-- Definitional unfolding of `forkTupleCoeff`. -/
theorem forkTupleCoeff_def (r τ : ℕ) (m : List ℕ) :
    forkTupleCoeff r τ m =
      2 * forkTupleAlpha r m + 2 * ((τ : ℝ) - 1) * forkTupleU r m +
        ((r : ℝ) - 1) * forkTupleV r m := by
  rw [forkTupleCoeff]

/-- Extension gain factor
$\rho_{r, \tau}(k, \beta) = (r - 1) + 2(\beta + \tau - r)\frac{H_k}{D_k}$. -/
noncomputable def forkRho (r τ k : ℕ) (β : ℝ) : ℝ :=
  (r : ℝ) - 1 + 2 * (β + (τ : ℝ) - (r : ℝ)) * (forkH r k : ℝ) / (forkD r k : ℝ)

/-- Definitional unfolding of `forkRho`. -/
theorem forkRho_def (r τ k : ℕ) (β : ℝ) :
    forkRho r τ k β =
      (r : ℝ) - 1 + 2 * (β + (τ : ℝ) - (r : ℝ)) * (forkH r k : ℝ) / (forkD r k : ℝ) := by
  rw [forkRho]

/-- Empty-tuple value $u(\emptyset) = 0$. -/
@[simp, grind =]
theorem forkTupleU_nil (r : ℕ) : forkTupleU r [] = 0 := by
  rw [forkTupleU_def, forkTupleParams_nil]

/-- Empty-tuple value $v(\emptyset) = 1$. -/
@[simp, grind =]
theorem forkTupleV_nil (r : ℕ) : forkTupleV r [] = 1 := by
  rw [forkTupleV_def, forkTupleParams_nil]

/-- Empty-tuple value $\alpha(\emptyset) = 0$. -/
@[simp, grind =]
theorem forkTupleAlpha_nil (r : ℕ) : forkTupleAlpha r [] = 0 := by
  rw [forkTupleAlpha_def, forkTupleParams_nil]

/-- Empty-tuple value $\beta(\emptyset) = 0$. -/
@[simp, grind =]
theorem forkTupleBeta_nil (r : ℕ) : forkTupleBeta r [] = 0 := by
  rw [forkTupleBeta_def, forkTupleParams_nil]

/-- Empty-tuple second-order coefficient $c_{r, \tau}(\emptyset) = r - 1$. -/
@[simp, grind =]
theorem forkTupleCoeff_nil (r τ : ℕ) : forkTupleCoeff r τ [] = (r : ℝ) - 1 := by
  simp [forkTupleCoeff]

/-- Recurrence $v(\boldsymbol{m} \mathbin{+\!+} [k]) = v(\boldsymbol{m})(1 - 2^{-k} D_k)$. -/
@[simp, grind =]
theorem forkTupleV_append_singleton (r : ℕ) (m : List ℕ) (k : ℕ) :
    forkTupleV r (m ++ [k]) = forkTupleV r m * (1 - (2 : ℝ)⁻¹ ^ k * (forkD r k : ℝ)) := by
  simp [forkTupleV, forkTupleStep]

/-- Difference identity $v(\boldsymbol{m}) - v(\boldsymbol{m} \mathbin{+\!+} [k])
= v(\boldsymbol{m})\,2^{-k} D_k$. -/
theorem forkTupleV_sub_append_singleton (r : ℕ) (m : List ℕ) (k : ℕ) :
    forkTupleV r m - forkTupleV r (m ++ [k]) =
      forkTupleV r m * (2 : ℝ)⁻¹ ^ k * (forkD r k : ℝ) := by
  rw [forkTupleV_append_singleton]
  ring

/-- Recurrence $u(\boldsymbol{m} \mathbin{+\!+} [k])
= u(\boldsymbol{m}) + v(\boldsymbol{m})\,2^{-k} H_k$. -/
@[simp, grind =]
theorem forkTupleU_append_singleton (r : ℕ) (m : List ℕ) (k : ℕ) :
    forkTupleU r (m ++ [k]) =
      forkTupleU r m + forkTupleV r m * (2 : ℝ)⁻¹ ^ k * (forkH r k : ℝ) := by
  simp [forkTupleU, forkTupleV, forkTupleStep]

/-- Recurrence $\alpha(\boldsymbol{m} \mathbin{+\!+} [k])
= \alpha(\boldsymbol{m}) + v(\boldsymbol{m})\,2^{-k}(\beta(\boldsymbol{m}) H_k + E_k)$. -/
@[simp, grind =]
theorem forkTupleAlpha_append_singleton (r : ℕ) (m : List ℕ) (k : ℕ) :
    forkTupleAlpha r (m ++ [k]) =
      forkTupleAlpha r m +
        forkTupleV r m * (2 : ℝ)⁻¹ ^ k *
          (forkTupleBeta r m * (forkH r k : ℝ) + (forkE r k : ℝ)) := by
  simp [forkTupleAlpha, forkTupleV, forkTupleBeta, forkTupleStep]

/-- Recurrence $\beta(\boldsymbol{m} \mathbin{+\!+} [k])
= \beta(\boldsymbol{m}) - \frac{G_k}{2^k - D_k}$. -/
@[simp, grind =]
theorem forkTupleBeta_append_singleton (r : ℕ) (m : List ℕ) (k : ℕ) :
    forkTupleBeta r (m ++ [k]) =
      forkTupleBeta r m - (forkG r k : ℝ) / ((2 : ℝ) ^ k - (forkD r k : ℝ)) := by
  simp [forkTupleBeta, forkTupleStep]

/-- Coefficient increment identity $c_{r, \tau}(\boldsymbol{m} \mathbin{+\!+} [k])
- c_{r, \tau}(\boldsymbol{m}) = (v(\boldsymbol{m}) - v(\boldsymbol{m} \mathbin{+\!+} [k]))\,
\rho_{r, \tau}(k, \beta(\boldsymbol{m}))$ for every $r \ge 1$. -/
theorem forkTupleCoeff_append_singleton {r : ℕ} (hr : 1 ≤ r) (τ : ℕ) (m : List ℕ) (k : ℕ) :
    forkTupleCoeff r τ (m ++ [k]) - forkTupleCoeff r τ m =
      (forkTupleV r m - forkTupleV r (m ++ [k])) * forkRho r τ k (forkTupleBeta r m) := by
  have hDpos : (0 : ℝ) < (forkD r k : ℝ) := Nat.cast_pos.2 (forkD_pos hr k)
  have hDne : (forkD r k : ℝ) ≠ 0 := hDpos.ne'
  have hE : (forkE r k : ℝ) = ((r : ℝ) - 1) * ((forkD r k : ℝ) - (forkH r k : ℝ)) := by
    have hEint := congrArg (Int.cast (R := ℝ)) (forkE_eq hr k)
    have hDnat := congrArg (Nat.cast (R := ℝ)) (forkD_eq_forkH_add_choose hr k)
    push_cast at hEint hDnat
    have hchoose : (k.choose (r - 1) : ℝ) = (forkD r k : ℝ) - (forkH r k : ℝ) := by linarith
    rw [hEint, hchoose]
  rw [forkTupleCoeff_def, forkTupleCoeff_def, forkTupleAlpha_append_singleton,
    forkTupleU_append_singleton, forkTupleV_sub_append_singleton, forkTupleV_append_singleton,
    forkRho_def, hE]
  field_simp [hDne]
  ring

/-- Strict positivity $0 < v(\boldsymbol{m})$ whenever every block size satisfies $r \le k$. -/
theorem forkTupleV_pos {r : ℕ} {m : List ℕ} (hm : ∀ k ∈ m, r ≤ k) :
    0 < forkTupleV r m := by
  induction m using List.reverseRecOn with
  | nil => simp
  | append_singleton m k ih =>
    have hm' : ∀ x ∈ m, r ≤ x := fun x hx ↦ hm x (List.mem_append_left _ hx)
    have hk : r ≤ k := hm k (by simp)
    have hD : (forkD r k : ℝ) < (2 : ℝ) ^ k := by
      exact_mod_cast forkD_lt_two_pow hk
    have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hprod : (2 : ℝ)⁻¹ ^ k * (forkD r k : ℝ) < 1 := by
      rw [inv_pow, inv_mul_lt_iff₀ hpow, mul_one]
      exact hD
    rw [forkTupleV_append_singleton]
    exact mul_pos (ih hm') (sub_pos.2 hprod)

/-- Upper bound $v(\boldsymbol{m}) \le 1$ whenever every block size satisfies $r \le k$. -/
theorem forkTupleV_le_one {r : ℕ} {m : List ℕ} (hm : ∀ k ∈ m, r ≤ k) :
    forkTupleV r m ≤ 1 := by
  induction m using List.reverseRecOn with
  | nil => simp
  | append_singleton m k ih =>
    have hm' : ∀ x ∈ m, r ≤ x := fun x hx ↦ hm x (List.mem_append_left _ hx)
    have hv_nonneg : 0 ≤ forkTupleV r m := (forkTupleV_pos hm').le
    have hfactor_le_one : 1 - (2 : ℝ)⁻¹ ^ k * (forkD r k : ℝ) ≤ 1 := by
      have hnonneg : 0 ≤ (2 : ℝ)⁻¹ ^ k * (forkD r k : ℝ) := by positivity
      linarith
    rw [forkTupleV_append_singleton]
    exact (mul_le_mul_of_nonneg_left hfactor_le_one hv_nonneg).trans (by simpa using ih hm')

/-- Repeated-block recurrence $v(\boldsymbol{m} \mathbin{+\!+} k^s)
= v(\boldsymbol{m})(1 - 2^{-k} D_k)^s$. -/
theorem forkTupleV_append_replicate (r : ℕ) (m : List ℕ) (s k : ℕ) :
    forkTupleV r (m ++ List.replicate s k) =
      forkTupleV r m * (1 - (2 : ℝ)⁻¹ ^ k * (forkD r k : ℝ)) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.replicate_succ', ← List.append_assoc, forkTupleV_append_singleton, ih, pow_succ]
    ring

/-- Repeated-block recurrence $\beta(\boldsymbol{m} \mathbin{+\!+} k^s)
= \beta(\boldsymbol{m}) - s\,\frac{G_k}{2^k - D_k}$. -/
theorem forkTupleBeta_append_replicate (r : ℕ) (m : List ℕ) (s k : ℕ) :
    forkTupleBeta r (m ++ List.replicate s k) =
      forkTupleBeta r m - (s : ℝ) * ((forkG r k : ℝ) / ((2 : ℝ) ^ k - (forkD r k : ℝ))) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.replicate_succ', ← List.append_assoc, forkTupleBeta_append_singleton, ih]
    push_cast
    ring

/-- Telescoping lower bound on $c_{r, \tau}(\boldsymbol{m} \mathbin{+\!+} k^s)
- c_{r, \tau}(\boldsymbol{m})$ when every intermediate $\rho_{r, \tau}$ is at least $c$. -/
theorem forkTupleCoeff_append_replicate_sub_ge {r : ℕ} (hr : 1 ≤ r) (τ : ℕ) {m : List ℕ}
    (hm : ∀ x ∈ m, r ≤ x) (s : ℕ) {k : ℕ} (hk : r ≤ k) {c : ℝ}
    (hρ : ∀ j < s, c ≤ forkRho r τ k (forkTupleBeta r (m ++ List.replicate j k))) :
    (forkTupleV r m - forkTupleV r (m ++ List.replicate s k)) * c ≤
      forkTupleCoeff r τ (m ++ List.replicate s k) - forkTupleCoeff r τ m := by
  induction s with
  | zero => simp
  | succ s ih =>
    have ih' := ih (fun j hj ↦ hρ j (Nat.lt_succ_of_lt hj))
    have hm_rep : ∀ x ∈ m ++ List.replicate s k, r ≤ x := by
      intro x hx
      rcases List.mem_append.1 hx with hxm | hxr
      · exact hm x hxm
      · rw [List.mem_replicate] at hxr
        exact hxr.2 ▸ hk
    have hv_pos : 0 ≤ forkTupleV r (m ++ List.replicate s k) := (forkTupleV_pos hm_rep).le
    have hv_diff_nonneg :
        0 ≤ forkTupleV r (m ++ List.replicate s k) -
          forkTupleV r ((m ++ List.replicate s k) ++ [k]) := by
      rw [forkTupleV_sub_append_singleton]
      positivity
    have hstep_eq := forkTupleCoeff_append_singleton hr τ (m ++ List.replicate s k) k
    have hstep_ge :
        (forkTupleV r (m ++ List.replicate s k) -
            forkTupleV r ((m ++ List.replicate s k) ++ [k])) * c ≤
          forkTupleCoeff r τ ((m ++ List.replicate s k) ++ [k]) -
            forkTupleCoeff r τ (m ++ List.replicate s k) := by
      rw [hstep_eq]
      exact mul_le_mul_of_nonneg_left (hρ s (Nat.lt_succ_self s)) hv_diff_nonneg
    have happ : m ++ List.replicate (s + 1) k = (m ++ List.replicate s k) ++ [k] := by
      rw [List.replicate_succ', List.append_assoc]
    rw [happ]
    linarith

end TupleParameters

section AsymptoticsAndDrift

private lemma choose_le_choose_sub_three {r m : ℕ} (hr : 3 ≤ r) (hm : 2 * r ≤ m)
    {j : ℕ} (hj : j ≤ r - 3) :
    m.choose j ≤ m.choose (r - 3) := by
  have hstep : ∀ d : ℕ, j + d ≤ r - 3 → m.choose j ≤ m.choose (j + d) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have hprev := ih (by omega)
      have hrel := Nat.choose_succ_right_eq m (j + d)
      have hlt : j + d + 1 ≤ m - (j + d) := by omega
      have hmul : m.choose (j + d) * (j + d + 1) ≤ m.choose (j + d + 1) * (j + d + 1) := by
        rw [hrel]
        exact Nat.mul_le_mul_left _ hlt
      have hnext := Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos (j + d))
      simpa [Nat.add_assoc] using hprev.trans hnext
  have hgoal := hstep (r - 3 - j) (by omega)
  rwa [Nat.add_sub_of_le hj] at hgoal

private lemma mul_choose_sub_two_le {r m : ℕ} (hr : 2 ≤ r) (hm : 2 * r ≤ m) :
    m * m.choose (r - 2) ≤ 2 * (r - 1) * forkD r m := by
  have hrel := Nat.choose_succ_right_eq m (r - 2)
  have hr2 : r - 2 + 1 = r - 1 := by omega
  rw [hr2] at hrel
  have hm_le : m ≤ 2 * (m - (r - 2)) := by omega
  calc
    m * m.choose (r - 2) ≤ 2 * (m - (r - 2)) * m.choose (r - 2) :=
      Nat.mul_le_mul_right _ hm_le
    _ = 2 * (m.choose (r - 2) * (m - (r - 2))) := by ring
    _ = 2 * (m.choose (r - 1) * (r - 1)) := by rw [← hrel]
    _ = 2 * (r - 1) * m.choose (r - 1) := by ring
    _ ≤ 2 * (r - 1) * forkD r m :=
      Nat.mul_le_mul_left _ (choose_pred_le_forkD (by omega) m)

private lemma sq_mul_forkD_sub_two_le {r m : ℕ} (hr : 2 ≤ r) (hm : 2 * r ≤ m) :
    m ^ 2 * forkD (r - 2) m ≤ 4 * (r - 2) ^ 2 * (r - 1) * forkD r m := by
  rcases eq_or_lt_of_le hr with rfl | hr3
  · simp
  · have hfork_le : forkD (r - 2) m ≤ (r - 2) * m.choose (r - 3) := by
      calc
        forkD (r - 2) m = ∑ j ∈ range (r - 2), m.choose j := forkD_def (r - 2) m
        _ ≤ ∑ _j ∈ range (r - 2), m.choose (r - 3) := by
          refine sum_le_sum fun j hj ↦ ?_
          rw [mem_range] at hj
          exact choose_le_choose_sub_three hr3 hm (by omega)
        _ = (r - 2) * m.choose (r - 3) := by simp
    have hrel1 := Nat.choose_succ_right_eq m (r - 3)
    have hrel2 := Nat.choose_succ_right_eq m (r - 2)
    have hidx1 : r - 3 + 1 = r - 2 := by omega
    have hidx2 : r - 2 + 1 = r - 1 := by omega
    rw [hidx1] at hrel1
    rw [hidx2] at hrel2
    have hm1 : m ≤ 2 * (m - (r - 3)) := by omega
    have hm2 : m ≤ 2 * (m - (r - 2)) := by omega
    have hmsq : m ^ 2 ≤ 4 * (m - (r - 3)) * (m - (r - 2)) := by
      calc
        m ^ 2 = m * m := sq m
        _ ≤ (2 * (m - (r - 3))) * (2 * (m - (r - 2))) := Nat.mul_le_mul hm1 hm2
        _ = 4 * (m - (r - 3)) * (m - (r - 2)) := by ring
    calc
      m ^ 2 * forkD (r - 2) m ≤
          (4 * (m - (r - 3)) * (m - (r - 2))) * ((r - 2) * m.choose (r - 3)) :=
        Nat.mul_le_mul hmsq hfork_le
      _ = 4 * (r - 2) * (m - (r - 2)) * (m.choose (r - 3) * (m - (r - 3))) := by ring
      _ = 4 * (r - 2) * (m - (r - 2)) * (m.choose (r - 2) * (r - 2)) := by rw [← hrel1]
      _ = 4 * (r - 2) ^ 2 * (m.choose (r - 2) * (m - (r - 2))) := by ring
      _ = 4 * (r - 2) ^ 2 * (m.choose (r - 1) * (r - 1)) := by rw [← hrel2]
      _ = 4 * (r - 2) ^ 2 * (r - 1) * m.choose (r - 1) := by ring
      _ ≤ 4 * (r - 2) ^ 2 * (r - 1) * forkD r m :=
        Nat.mul_le_mul_left _ (choose_pred_le_forkD (by omega) m)

/-- Explicit non-asymptotic remainder bound
$\left|\frac{H_m}{D_m} - \frac{r - 1}{m}\right| \le \frac{2(r - 1)(2(r - 2)^2 + 1)}{m^2}$ for
$r \ge 2$ and $m \ge 2 r$. -/
theorem abs_forkH_div_forkD_sub_le {r m : ℕ} (hr : 2 ≤ r) (hm : 2 * r ≤ m) :
    |(forkH r m : ℝ) / (forkD r m : ℝ) - ((r : ℝ) - 1) / (m : ℝ)| ≤
      2 * ((r : ℝ) - 1) * (2 * ((r - 2 : ℕ) : ℝ) ^ 2 + 1) / (m : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hD_pos : (0 : ℝ) < (forkD r m : ℝ) := Nat.cast_pos.2 (forkD_pos (by omega) m)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hD_ne : (forkD r m : ℝ) ≠ 0 := hD_pos.ne'
  have hD_split : (forkD r m : ℝ) = (forkH r m : ℝ) + (m.choose (r - 1) : ℝ) := by
    exact_mod_cast forkD_eq_forkH_add_choose (by omega) m
  have hH_split : (forkH r m : ℝ) = (forkD (r - 2) m : ℝ) + (m.choose (r - 2) : ℝ) := by
    have h := forkD_eq_forkH_add_choose (r := r - 1) (by omega) m
    have hr2 : r - 1 - 1 = r - 2 := by omega
    rw [forkH_eq_forkD_pred (r - 1) m, hr2, ← forkH_eq_forkD_pred r m] at h
    exact_mod_cast h
  have hchoose_rel : ((r : ℝ) - 1) * (m.choose (r - 1) : ℝ) =
      ((m : ℝ) - (r : ℝ) + 2) * (m.choose (r - 2) : ℝ) := by
    have hnat := Nat.choose_succ_right_eq m (r - 2)
    have hr1 : r - 2 + 1 = r - 1 := by omega
    rw [hr1] at hnat
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    have hsub1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hsub2 : ((m - (r - 2) : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) + 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    push_cast at hcast
    rw [hsub1, hsub2] at hcast
    linarith
  have hnum : (m : ℝ) * (forkH r m : ℝ) - ((r : ℝ) - 1) * (forkD r m : ℝ) =
      ((m : ℝ) - (r : ℝ) + 1) * (forkD (r - 2) m : ℝ) - (m.choose (r - 2) : ℝ) := by
    rw [hD_split, hH_split]
    linarith [hchoose_rel]
  have hsub1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hb1 : (m : ℝ) * (m.choose (r - 2) : ℝ) ≤ 2 * ((r : ℝ) - 1) * (forkD r m : ℝ) := by
    have hb1_real : ((m * m.choose (r - 2) : ℕ) : ℝ) ≤
        ((2 * (r - 1) * forkD r m : ℕ) : ℝ) := Nat.cast_le.2 (mul_choose_sub_two_le hr hm)
    push_cast at hb1_real
    rwa [hsub1] at hb1_real
  have hb2 : (m : ℝ) ^ 2 * (forkD (r - 2) m : ℝ) ≤
      4 * ((r - 2 : ℕ) : ℝ) ^ 2 * ((r : ℝ) - 1) * (forkD r m : ℝ) := by
    have hb2_real : ((m ^ 2 * forkD (r - 2) m : ℕ) : ℝ) ≤
        ((4 * (r - 2) ^ 2 * (r - 1) * forkD r m : ℕ) : ℝ) :=
      Nat.cast_le.2 (sq_mul_forkD_sub_two_le hr hm)
    push_cast at hb2_real
    rwa [hsub1] at hb2_real
  have hm_coeff_le : (m : ℝ) - (r : ℝ) + 1 ≤ (m : ℝ) := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hm_coeff_nonneg : 0 ≤ (m : ℝ) - (r : ℝ) + 1 := by
    have : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 (by omega)
    linarith
  have habs_num : |(m : ℝ) * (forkH r m : ℝ) - ((r : ℝ) - 1) * (forkD r m : ℝ)| * (m : ℝ) ≤
      2 * ((r : ℝ) - 1) * (2 * ((r - 2 : ℕ) : ℝ) ^ 2 + 1) * (forkD r m : ℝ) := by
    have hmul_abs :
        |(m : ℝ) * (forkH r m : ℝ) - ((r : ℝ) - 1) * (forkD r m : ℝ)| * (m : ℝ) =
          |((m : ℝ) - (r : ℝ) + 1) * (forkD (r - 2) m : ℝ) * (m : ℝ) -
            (m : ℝ) * (m.choose (r - 2) : ℝ)| := by
      rw [hnum]
      conv_lhs => arg 2; rw [← abs_of_pos hm_pos]
      rw [← abs_mul]
      exact congrArg abs (by ring)
    have hrhs_split :
        2 * ((r : ℝ) - 1) * (2 * ((r - 2 : ℕ) : ℝ) ^ 2 + 1) * (forkD r m : ℝ) =
          4 * ((r - 2 : ℕ) : ℝ) ^ 2 * ((r : ℝ) - 1) * (forkD r m : ℝ) +
            2 * ((r : ℝ) - 1) * (forkD r m : ℝ) := by
      ring
    have hterm1 : ((m : ℝ) - (r : ℝ) + 1) * (forkD (r - 2) m : ℝ) * (m : ℝ) ≤
        4 * ((r - 2 : ℕ) : ℝ) ^ 2 * ((r : ℝ) - 1) * (forkD r m : ℝ) := by
      calc
        ((m : ℝ) - (r : ℝ) + 1) * (forkD (r - 2) m : ℝ) * (m : ℝ) ≤
            (m : ℝ) * (forkD (r - 2) m : ℝ) * (m : ℝ) := by
          gcongr
        _ = (m : ℝ) ^ 2 * (forkD (r - 2) m : ℝ) := by ring
        _ ≤ 4 * ((r - 2 : ℕ) : ℝ) ^ 2 * ((r : ℝ) - 1) * (forkD r m : ℝ) := hb2
    have hterm1_nonneg :
        0 ≤ ((m : ℝ) - (r : ℝ) + 1) * (forkD (r - 2) m : ℝ) * (m : ℝ) := by positivity
    have hterm2_nonneg : 0 ≤ (m : ℝ) * (m.choose (r - 2) : ℝ) := by positivity
    rw [hmul_abs, hrhs_split, abs_le]
    constructor <;> linarith
  have hdiff : (forkH r m : ℝ) / (forkD r m : ℝ) - ((r : ℝ) - 1) / (m : ℝ) =
      ((m : ℝ) * (forkH r m : ℝ) - ((r : ℝ) - 1) * (forkD r m : ℝ)) /
        ((forkD r m : ℝ) * (m : ℝ)) := by
    field_simp [hD_ne, hm_ne]
  rw [hdiff, abs_div, abs_of_pos (mul_pos hD_pos hm_pos), div_le_div_iff₀ (mul_pos hD_pos hm_pos)
    (sq_pos_of_pos hm_pos)]
  calc
    |(m : ℝ) * (forkH r m : ℝ) - ((r : ℝ) - 1) * (forkD r m : ℝ)| * (m : ℝ) ^ 2 =
        (|(m : ℝ) * (forkH r m : ℝ) - ((r : ℝ) - 1) * (forkD r m : ℝ)| * (m : ℝ)) * (m : ℝ) := by
      ring
    _ ≤ (2 * ((r : ℝ) - 1) * (2 * ((r - 2 : ℕ) : ℝ) ^ 2 + 1) * (forkD r m : ℝ)) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right habs_num hm_pos.le
    _ = 2 * ((r : ℝ) - 1) * (2 * ((r - 2 : ℕ) : ℝ) ^ 2 + 1) * ((forkD r m : ℝ) * (m : ℝ)) := by
      ring

/-- Asymptotic expansion $\frac{H_m}{D_m} - \frac{r - 1}{m} = O_r(m^{-2})$ as $m \to \infty$ for
fixed $r \ge 2$. -/
theorem forkH_div_forkD_sub_isBigO {r : ℕ} (hr : 2 ≤ r) :
    (fun m : ℕ ↦ (forkH r m : ℝ) / (forkD r m : ℝ) - ((r : ℝ) - 1) / (m : ℝ)) =O[Filter.atTop]
      (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) := by
  refine Asymptotics.IsBigO.of_bound (2 * ((r : ℝ) - 1) * (2 * ((r - 2 : ℕ) : ℝ) ^ 2 + 1)) ?_
  filter_upwards [Filter.eventually_ge_atTop (2 * r)] with m hm
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_sq, ← div_eq_mul_inv]
  exact abs_forkH_div_forkD_sub_le hr hm

/-- Eventual upper bound $\frac{H_m}{D_m} \le \frac{2(r - 1)}{m}$ for sufficiently large $m$ and
fixed $r \ge 2$. -/
theorem eventually_forkH_div_forkD_le {r : ℕ} (hr : 2 ≤ r) :
    ∀ᶠ m : ℕ in Filter.atTop, (forkH r m : ℝ) / (forkD r m : ℝ) ≤ 2 * ((r : ℝ) - 1) / (m : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop (max (2 * r) (2 * (2 * (r - 2) ^ 2 + 1)))] with m hm
  have hm1 : 2 * r ≤ m := (le_max_left _ _).trans hm
  have hm2 : 2 * (2 * (r - 2) ^ 2 + 1) ≤ m := (le_max_right _ _).trans hm
  have habs := abs_forkH_div_forkD_sub_le hr hm1
  have hle := (le_abs_self _).trans habs
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hm2_real : 2 * (2 * ((r - 2 : ℕ) : ℝ) ^ 2 + 1) ≤ (m : ℝ) := by
    exact_mod_cast hm2
  have hr_nonneg : 0 ≤ (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hrem : 2 * ((r : ℝ) - 1) * (2 * ((r - 2 : ℕ) : ℝ) ^ 2 + 1) / (m : ℝ) ^ 2 ≤
      ((r : ℝ) - 1) / (m : ℝ) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hm_pos) hm_pos]
    calc
      2 * ((r : ℝ) - 1) * (2 * ((r - 2 : ℕ) : ℝ) ^ 2 + 1) * (m : ℝ) =
          ((r : ℝ) - 1) * (m : ℝ) * (2 * (2 * ((r - 2 : ℕ) : ℝ) ^ 2 + 1)) := by ring
      _ ≤ ((r : ℝ) - 1) * (m : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hm2_real (mul_nonneg hr_nonneg hm_pos.le)
      _ = ((r : ℝ) - 1) * (m : ℝ) ^ 2 := by ring
  have htwo : 2 * ((r : ℝ) - 1) / (m : ℝ) = ((r : ℝ) - 1) / (m : ℝ) + ((r : ℝ) - 1) / (m : ℝ) := by
    ring
  linarith

/-- Exponential decay $2^{-m} D_m \to 0$ as $m \to \infty$ for every fixed $r \in \mathbb{N}$. -/
theorem tendsto_two_inv_pow_mul_forkD (r : ℕ) :
    Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m * (forkD r m : ℝ)) Filter.atTop (nhds 0) := by
  have hterm : ∀ j : ℕ,
      Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m * (m.choose j : ℝ)) Filter.atTop (nhds 0) := by
    intro j
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_const_div_const_pow_of_one_lt j one_lt_two) (fun m ↦ by positivity) ?_
    intro m
    dsimp only
    rw [inv_pow, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Nat.choose_le_pow m j
  induction r with
  | zero => simp
  | succ r ih =>
    have hadd := ih.add (hterm r)
    rw [add_zero] at hadd
    refine hadd.congr fun m ↦ ?_
    simp [forkD_succ_left, mul_add]

/-- Strict positivity $\beta(\boldsymbol{m}) - \beta(\boldsymbol{m} \mathbin{+\!+} [k]) > 0$
whenever $1 \le r \le k$. -/
theorem forkTupleBeta_sub_append_singleton_pos {r k : ℕ} (hr : 1 ≤ r) (hrm : r ≤ k)
    (m : List ℕ) :
    0 < forkTupleBeta r m - forkTupleBeta r (m ++ [k]) := by
  have hdiff : forkTupleBeta r m - forkTupleBeta r (m ++ [k]) =
      (forkG r k : ℝ) / ((2 : ℝ) ^ k - (forkD r k : ℝ)) := by
    rw [forkTupleBeta_append_singleton]
    ring
  rw [hdiff]
  have hG : (0 : ℝ) < (forkG r k : ℝ) := Int.cast_pos.2 (forkG_pos hr hrm)
  have hD : (forkD r k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast forkD_lt_two_pow hrm
  exact div_pos hG (sub_pos.2 hD)

/-- Upper drift bound $\beta(\boldsymbol{m}) - \beta(\boldsymbol{m} \mathbin{+\!+} [k])
\le 2 k\,2^{-k} D_k$ whenever $r \le k$ and $2^{-k} D_k \le 1 / 2$. -/
theorem forkTupleBeta_sub_append_singleton_le {r k : ℕ} (hrm : r ≤ k)
    (hD_half : (2 : ℝ)⁻¹ ^ k * (forkD r k : ℝ) ≤ 1 / 2) (m : List ℕ) :
    forkTupleBeta r m - forkTupleBeta r (m ++ [k]) ≤
      2 * (k : ℝ) * (2 : ℝ)⁻¹ ^ k * (forkD r k : ℝ) := by
  have hdiff : forkTupleBeta r m - forkTupleBeta r (m ++ [k]) =
      (forkG r k : ℝ) / ((2 : ℝ) ^ k - (forkD r k : ℝ)) := by
    rw [forkTupleBeta_append_singleton]
    ring
  rw [hdiff]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hD_lt : (forkD r k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast forkD_lt_two_pow hrm
  have hdenom_pos : 0 < (2 : ℝ) ^ k - (forkD r k : ℝ) := sub_pos.2 hD_lt
  have hcancel : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by rw [← mul_pow]; norm_num
  have hdenom_ge : (2 : ℝ) ^ k / 2 ≤ (2 : ℝ) ^ k - (forkD r k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hD_half hpow_pos.le
    have h1 : (forkD r k : ℝ) ≤ (2 : ℝ) ^ k / 2 := by
      calc
        (forkD r k : ℝ) = (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ k * (forkD r k : ℝ)) := by
          rw [← mul_assoc, hcancel, one_mul]
        _ ≤ (2 : ℝ) ^ k * (1 / 2) := hmul
        _ = (2 : ℝ) ^ k / 2 := by ring
    linarith
  have hG_le : (forkG r k : ℝ) ≤ (k : ℝ) * (forkD r k : ℝ) := by
    exact_mod_cast forkG_le_mul_forkD r k
  rw [div_le_iff₀ hdenom_pos]
  calc
    (forkG r k : ℝ) ≤ (k : ℝ) * (forkD r k : ℝ) := hG_le
    _ = (2 * (k : ℝ) * (2 : ℝ)⁻¹ ^ k * (forkD r k : ℝ)) * ((2 : ℝ) ^ k / 2) := by
      calc
        (k : ℝ) * (forkD r k : ℝ) =
            (k : ℝ) * (forkD r k : ℝ) * ((2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k) := by rw [hcancel, mul_one]
        _ = (2 * (k : ℝ) * (2 : ℝ)⁻¹ ^ k * (forkD r k : ℝ)) * ((2 : ℝ) ^ k / 2) := by ring
    _ ≤ (2 * (k : ℝ) * (2 : ℝ)⁻¹ ^ k * (forkD r k : ℝ)) *
        ((2 : ℝ) ^ k - (forkD r k : ℝ)) :=
      mul_le_mul_of_nonneg_left hdenom_ge (by positivity)

/-- Combined $\beta$-drift inequality $0 < \beta - \beta' \le 2 k\,2^{-k} D_k$ for $1 \le r \le k$
and $2^{-k} D_k \le 1 / 2$. -/
theorem forkTupleBeta_drift_bounds {r k : ℕ} (hr : 1 ≤ r) (hrm : r ≤ k)
    (hD_half : (2 : ℝ)⁻¹ ^ k * (forkD r k : ℝ) ≤ 1 / 2) (m : List ℕ) :
    0 < forkTupleBeta r m - forkTupleBeta r (m ++ [k]) ∧
      forkTupleBeta r m - forkTupleBeta r (m ++ [k]) ≤
        2 * (k : ℝ) * (2 : ℝ)⁻¹ ^ k * (forkD r k : ℝ) :=
  ⟨forkTupleBeta_sub_append_singleton_pos hr hrm m,
   forkTupleBeta_sub_append_singleton_le hrm hD_half m⟩

/-- Multi-step $\beta$-drift bound
$|\beta(\boldsymbol{m} \mathbin{+\!+} k^j) - \beta(\boldsymbol{m})| \le 2 j k\,2^{-k} D_k$
whenever $1 \le r \le k$ and $2^{-k} D_k \le 1 / 2$. -/
theorem abs_forkTupleBeta_append_replicate_sub_le {r k : ℕ} (hr : 1 ≤ r) (hrm : r ≤ k)
    (hD_half : (2 : ℝ)⁻¹ ^ k * (forkD r k : ℝ) ≤ 1 / 2) (m : List ℕ) (j : ℕ) :
    |forkTupleBeta r (m ++ List.replicate j k) - forkTupleBeta r m| ≤
      2 * (j : ℝ) * (k : ℝ) * (2 : ℝ)⁻¹ ^ k * (forkD r k : ℝ) := by
  have hstep_pos := forkTupleBeta_sub_append_singleton_pos hr hrm m
  have hstep_le := forkTupleBeta_sub_append_singleton_le hrm hD_half m
  have hstep_eq : forkTupleBeta r m - forkTupleBeta r (m ++ [k]) =
      (forkG r k : ℝ) / ((2 : ℝ) ^ k - (forkD r k : ℝ)) := by
    rw [forkTupleBeta_append_singleton]
    ring
  rw [forkTupleBeta_append_replicate]
  have hsub : forkTupleBeta r m -
      (j : ℝ) * ((forkG r k : ℝ) / ((2 : ℝ) ^ k - (forkD r k : ℝ))) - forkTupleBeta r m =
      -((j : ℝ) * (forkTupleBeta r m - forkTupleBeta r (m ++ [k]))) := by
    rw [hstep_eq]
    ring
  rw [hsub, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg j) hstep_pos.le)]
  calc
    (j : ℝ) * (forkTupleBeta r m - forkTupleBeta r (m ++ [k])) ≤
        (j : ℝ) * (2 * (k : ℝ) * (2 : ℝ)⁻¹ ^ k * (forkD r k : ℝ)) :=
      mul_le_mul_of_nonneg_left hstep_le (Nat.cast_nonneg j)
    _ = 2 * (j : ℝ) * (k : ℝ) * (2 : ℝ)⁻¹ ^ k * (forkD r k : ℝ) := by ring

end AsymptoticsAndDrift

end Papers.arxiv_2609_30336
