module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamed El Morsalani and Mohammed Barkatou, "Non-Autonomous Return Dynamics for Nested Convex
Bodies: Cubic Tangency, Summable Geometric Variation, and Critical Regimes", arXiv:2604.09872 (v2),
https://arxiv.org/abs/2604.09872v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_09872.GeometricTransition

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smooth Jet Dependence and Diagonal Vanishing for Transition Taylor Coefficients

This module establishes that every Taylor coefficient $\alpha_{k,j}$ of the scalar geometric
transition defect $G_k(s) - s$ at the origin depends smoothly (in fact polynomially) on the
nontrivial finite-order boundary jets $J_0^{j+2} f_k$ and $J_0^{j+2} f_{k+1}$, vanishes identically
on the diagonal $J_0^{j+2} f_{k+1} = J_0^{j+2} f_k$, satisfies a uniform Lipschitz jet bound on
every bounded jet set, and converges to $0$ whenever the boundary jets converge.

## Main declarations

* `Papers.arxiv_2604_09872.boundaryJet`: nontrivial $r$-jet
  $J_0^r f = (f''(0), f'''(0), \dots, f^{(r)}(0)) \in \mathbb{R}^{r - 1}$ at the origin, with
  `boundaryJet_def` and `boundaryJet_apply`.
* `Papers.arxiv_2604_09872.NestedConvexGraphs.transitionTaylorCoeff`: $j$-th Taylor coefficient
  $\alpha_{k,j} = (G_k - \mathrm{Id})^{(j)}(0) / j!$ of the scalar transition defect, with
  `transitionTaylorCoeff_def` and `transitionTaylorCoeff_zero`.
* `Papers.arxiv_2604_09872.jetTaylorCoeffMap`: explicit universal polynomial jet map producing
  the $j$-th Taylor coefficient of $G_k - \mathrm{Id}$ from the $(j + 2)$-jets of $f_k$ and
  $f_{k+1}$.
* `Papers.arxiv_2604_09872.contDiff_jetTaylorCoeffMap`,
  `Papers.arxiv_2604_09872.jetTaylorCoeffMap_diag`,
  `Papers.arxiv_2604_09872.transitionTaylorCoeff_eq_jetTaylorCoeffMap`,
  `Papers.arxiv_2604_09872.transitionTaylorCoeff_eq_zero_of_boundaryJet_eq`: smoothness,
  algebraic diagonal vanishing, and exact Taylor coefficient identification.
* `Papers.arxiv_2604_09872.abs_jetTaylorCoeffMap_le`,
  `Papers.arxiv_2604_09872.abs_transitionTaylorCoeff_le`,
  `Papers.arxiv_2604_09872.jet_diagonal_vanishing`: uniform Lipschitz jet bounds on bounded jet
  sets and the full jet-dependence / diagonal-vanishing result.
* `Papers.arxiv_2604_09872.tendsto_transitionTaylorCoeff_zero_of_tendsto_jet`: vanishing of
  every defined Taylor coefficient $\alpha_{k,j} \to 0$ when the boundary jets converge.

## Source correspondence

Formalizes the jet-dependence and diagonal-vanishing principle in Section 3 of
`cubic_Dynamics_v3.tex` (`arXiv:2604.09872v2`):
* `\label{prop:jet-diagonal-vanishing}` — `jet_diagonal_vanishing`, `contDiff_jetTaylorCoeffMap`,
  `jetTaylorCoeffMap_diag`, and `transitionTaylorCoeff_eq_jetTaylorCoeffMap`.
* `\label{eq:coefficient-jet-bound}` — `abs_jetTaylorCoeffMap_le` and
  `abs_transitionTaylorCoeff_le`.
* `\label{eq:coefficients-vanish}` — `tendsto_transitionTaylorCoeff_zero_of_tendsto_jet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_09872

open Filter Topology

/-! ### Boundary jets and transition Taylor coefficients -/

/-- The nontrivial `r`-jet `J_0^r f = (f''(0), f'''(0), ..., f^{(r)}(0))` of a boundary graph
`f : ℝ → ℝ` at the common tangency point `0`. -/
noncomputable def boundaryJet (r : ℕ) (f : ℝ → ℝ) : Fin (r - 1) → ℝ :=
  fun i ↦ iteratedDeriv (i.val + 2) f 0

theorem boundaryJet_def (r : ℕ) (f : ℝ → ℝ) :
    boundaryJet r f = fun i ↦ iteratedDeriv (i.val + 2) f 0 := by
  ext i; rfl

@[simp]
theorem boundaryJet_apply (r : ℕ) (f : ℝ → ℝ) (i : Fin (r - 1)) :
    boundaryJet r f i = iteratedDeriv (i.val + 2) f 0 := by
  rw [boundaryJet_def]

/-- The `j`-th Taylor coefficient `α_{k,j} = (G_k - Id)^{(j)}(0) / j!` of the scalar transition
defect `s ↦ G.scalarTransition k s - s` at the origin. -/
noncomputable def NestedConvexGraphs.transitionTaylorCoeff (G : NestedConvexGraphs)
    (k j : ℕ) : ℝ :=
  iteratedDeriv j (fun s ↦ G.scalarTransition k s - s) 0 / (j.factorial : ℝ)

theorem transitionTaylorCoeff_def (G : NestedConvexGraphs) (k j : ℕ) :
    G.transitionTaylorCoeff k j =
      iteratedDeriv j (fun s ↦ G.scalarTransition k s - s) 0 / (j.factorial : ℝ) := by
  rw [NestedConvexGraphs.transitionTaylorCoeff]

@[simp]
theorem transitionTaylorCoeff_zero (G : NestedConvexGraphs) (k : ℕ) :
    G.transitionTaylorCoeff k 0 = 0 := by
  rw [transitionTaylorCoeff_def]; simp

/-! ### Formal power series algebra for the local transition jets -/

private def idSer : ℕ → ℝ := fun n ↦ if n = 1 then 1 else 0

private def serMul (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), a k * b (n - k)

private def serPow (b : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun n ↦ if n = 0 then 1 else 0
  | m + 1 => serMul (serPow b m) b

private def serComp (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), a m * serPow b m n

private noncomputable def serInteg (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else a (n - 1) / (n : ℝ)

private noncomputable def sqrtSeries : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    ((if n = 0 then (1 : ℝ) else 0) -
      ∑ i : Fin n, sqrtSeries (i.val + 1) * sqrtSeries (n - i.val)) / 2
termination_by n => n

private noncomputable def serInv (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    (let b : ℕ → ℝ := fun k ↦ if k < n + 2 then serInv a k else 0;
    -∑ i : Fin (n + 1), a (i.val + 2) * serPow b (i.val + 2) (n + 2))
termination_by n => n

private noncomputable def fSer {N : ℕ} (u : Fin (N + 1) → ℝ) (n : ℕ) : ℝ :=
  if h : 2 ≤ n ∧ n ≤ N + 2 then u ⟨n - 2, by omega⟩ / (n.factorial : ℝ) else 0

private noncomputable def fDerivSer {N : ℕ} (u : Fin (N + 1) → ℝ) (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * fSer u (n + 1)

private noncomputable def lamSer {N : ℕ} (u v : Fin (N + 1) → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    (let l : ℕ → ℝ := fun k ↦ if k < n + 2 then lamSer u v k else 0
    let xS : ℕ → ℝ := fun m ↦ idSer m + serMul l (fDerivSer u) m
    fSer u (n + 2) - serComp (fSer v) xS (n + 2))
termination_by n => n

private noncomputable def XSer {N : ℕ} (u v : Fin (N + 1) → ℝ) (n : ℕ) : ℝ :=
  idSer n + serMul (lamSer u v) (fDerivSer u) n

private noncomputable def sSer {N : ℕ} (u : Fin (N + 1) → ℝ) : ℕ → ℝ :=
  serInteg (serComp sqrtSeries (serMul (fDerivSer u) (fDerivSer u)))

private noncomputable def GSer {N : ℕ} (u v : Fin (N + 1) → ℝ) : ℕ → ℝ :=
  serComp (sSer v) (serComp (XSer u v) (serInv (sSer u)))

private lemma serMul_congr {a a' b b' : ℕ → ℝ} {n : ℕ}
    (ha : ∀ k ≤ n, a k = a' k) (hb : ∀ k ≤ n, b k = b' k) :
    serMul a b n = serMul a' b' n := by
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [ha k hkn, hb (n - k) (Nat.sub_le n k)]

private lemma serMul_zero_left (b : ℕ → ℝ) (n : ℕ) : serMul (fun _ ↦ 0) b n = 0 := by
  simp [serMul]

private lemma serMul_split_succ (a b : ℕ → ℝ) (n : ℕ) :
    serMul a b (n + 1) =
      a 0 * b (n + 1) + a (n + 1) * b 0 +
        ∑ i : Fin n, a (i.val + 1) * b (n - i.val) := by
  unfold serMul
  rw [Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_succ', Nat.sub_zero]
  have hsum :
      ∑ k ∈ Finset.range n, a (k + 1) * b (n + 1 - (k + 1)) =
        ∑ i : Fin n, a (i.val + 1) * b (n - i.val) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ a (k + 1) * b (n - k))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_sub_add_right]
  rw [hsum]; ring

private lemma serPow_one (b : ℕ → ℝ) (n : ℕ) : serPow b 1 n = b n := by
  simp only [serPow, serMul]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [hk]
  · simp

private lemma serPow_eq_zero_of_lt {b : ℕ → ℝ} (hb : b 0 = 0) :
    ∀ {m n : ℕ}, n < m → serPow b m n = 0
  | 0, _, h => by omega
  | m + 1, n, h => by
    simp only [serPow, serMul]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkm : k < m
    · rw [serPow_eq_zero_of_lt hb hkm, zero_mul]
    · have hkn_eq : n - k = 0 := by omega
      rw [hkn_eq, hb, mul_zero]

private lemma serPow_congr_of_zero {b b' : ℕ → ℝ} (hb : b 0 = 0) (hb' : b' 0 = 0) :
    ∀ {m n : ℕ}, (∀ k, k + m ≤ n + 1 → b k = b' k) → serPow b m n = serPow b' m n
  | 0, _, _ => rfl
  | m + 1, n, h => by
    simp only [serPow, serMul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkn_eq : k = n
    · subst hkn_eq; rw [Nat.sub_self, hb, hb', mul_zero, mul_zero]
    · by_cases hkm : k < m
      · rw [serPow_eq_zero_of_lt hb hkm, serPow_eq_zero_of_lt hb' hkm, zero_mul, zero_mul]
      · have h1 : serPow b m k = serPow b' m k :=
          serPow_congr_of_zero hb hb' fun i hi ↦ h i (by omega)
        have h2 : b (n - k) = b' (n - k) := h (n - k) (by omega)
        rw [h1, h2]

private lemma serPow_idSer : ∀ (m n : ℕ), serPow idSer m n = if n = m then 1 else 0
  | 0, _ => rfl
  | m + 1, n => by
    simp only [serPow, serMul]
    by_cases hmn : m ≤ n
    · rw [Finset.sum_eq_single m]
      · rw [serPow_idSer m m, ite_eq_left rfl, one_mul, idSer]
        by_cases h : n = m + 1
        · subst h; simp
        · rw [ite_eq_right (by omega), ite_eq_right h]
      · intro k _ hkm
        rw [serPow_idSer m k, ite_eq_right hkm, zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_range.mpr (by omega)))
    · rw [ite_eq_right (by omega)]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [serPow_idSer m k, ite_eq_right (by omega), zero_mul]

private lemma serComp_zero (a b : ℕ → ℝ) : serComp a b 0 = a 0 := by
  simp [serComp, serPow]

private lemma serComp_one (a b : ℕ → ℝ) : serComp a b 1 = a 1 * b 1 := by
  simp [serComp, Finset.sum_range_succ, serPow, serMul]

private lemma serComp_add_two (a b : ℕ → ℝ) (n : ℕ) :
    serComp a b (n + 2) =
      a 1 * b (n + 2) +
        ∑ i : Fin (n + 1), a (i.val + 2) * serPow b (i.val + 2) (n + 2) := by
  unfold serComp
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : serPow b 0 (n + 2) = 0 := by simp [serPow]
  have h1 : serPow b 1 (n + 2) = b (n + 2) := serPow_one b (n + 2)
  rw [h0, mul_zero, add_zero, h1]
  have hsum :
      ∑ k ∈ Finset.range (n + 1), a (k + 1 + 1) * serPow b (k + 1 + 1) (n + 2) =
        ∑ i : Fin (n + 1), a (i.val + 2) * serPow b (i.val + 2) (n + 2) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ a (k + 2) * serPow b (k + 2) (n + 2))]
  rw [hsum]; ring

private lemma serComp_idSer_right (a : ℕ → ℝ) (n : ℕ) : serComp a idSer n = a n := by
  unfold serComp
  rw [Finset.sum_eq_single n]
  · rw [serPow_idSer n n, ite_eq_left rfl, mul_one]
  · intro m _ hmn; rw [serPow_idSer m n, ite_eq_right (Ne.symm hmn), mul_zero]
  · intro hn; exact False.elim (hn (Finset.mem_range.mpr (Nat.lt_succ_self n)))

private lemma serComp_idSer_left {b : ℕ → ℝ} (hb : b 0 = 0) (n : ℕ) :
    serComp idSer b n = b n := by
  cases n with
  | zero => rw [serComp_zero, idSer, ite_eq_right (by omega), hb]
  | succ m =>
    unfold serComp
    rw [Finset.sum_eq_single 1]
    · rw [idSer, ite_eq_left rfl, one_mul, serPow_one]
    · intro k _ hk; rw [idSer, ite_eq_right hk, zero_mul]
    · intro h1; exact False.elim (h1 (Finset.mem_range.mpr (by omega)))

private lemma serComp_congr_of_lt {a b b' : ℕ → ℝ} (ha0 : a 0 = 0) (ha1 : a 1 = 0)
    (hb : b 0 = 0) (hb' : b' 0 = 0) {n : ℕ} (h : ∀ k < n, b k = b' k) :
    serComp a b n = serComp a b' n := by
  unfold serComp
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  match m with
  | 0 => rw [ha0, zero_mul, zero_mul]
  | 1 => rw [ha1, zero_mul, zero_mul]
  | m + 2 =>
    congr 1
    exact serPow_congr_of_zero hb hb' fun k hk ↦ h k (by omega)

private lemma serInv_zero (a : ℕ → ℝ) : serInv a 0 = 0 := by simp [serInv]

private lemma serInv_one (a : ℕ → ℝ) : serInv a 1 = 1 := by simp [serInv]

private lemma serInv_add_two (a : ℕ → ℝ) (n : ℕ) :
    serInv a (n + 2) =
      -∑ i : Fin (n + 1), a (i.val + 2) * serPow (serInv a) (i.val + 2) (n + 2) := by
  rw [serInv.eq_3]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  let b : ℕ → ℝ := fun k ↦ if k < n + 2 then serInv a k else 0
  have hb0 : b 0 = 0 := by simp [b, serInv_zero]
  exact serPow_congr_of_zero hb0 (serInv_zero a) fun k hk ↦ by
    dsimp only [b]; simp [show k < n + 2 by omega]

private lemma serComp_serInv {a : ℕ → ℝ} (ha0 : a 0 = 0) (ha1 : a 1 = 1) (n : ℕ) :
    serComp a (serInv a) n = idSer n := by
  match n with
  | 0 => rw [serComp_zero, ha0, idSer, ite_eq_right (by omega)]
  | 1 => rw [serComp_one, ha1, serInv_one, mul_one, idSer, ite_eq_left rfl]
  | n + 2 =>
    rw [serComp_add_two, ha1, one_mul, serInv_add_two, idSer, ite_eq_right (by omega)]
    ring

private lemma fSer_zero {N : ℕ} (u : Fin (N + 1) → ℝ) : fSer u 0 = 0 := by simp [fSer]

private lemma fSer_one {N : ℕ} (u : Fin (N + 1) → ℝ) : fSer u 1 = 0 := by simp [fSer]

private lemma fDerivSer_zero {N : ℕ} (u : Fin (N + 1) → ℝ) : fDerivSer u 0 = 0 := by
  simp [fDerivSer, fSer_one]

private lemma lamSer_zero {N : ℕ} (u v : Fin (N + 1) → ℝ) : lamSer u v 0 = 0 := by simp [lamSer]

private lemma lamSer_one {N : ℕ} (u v : Fin (N + 1) → ℝ) : lamSer u v 1 = 0 := by simp [lamSer]

private lemma XSer_zero {N : ℕ} (u v : Fin (N + 1) → ℝ) : XSer u v 0 = 0 := by
  simp [XSer, idSer, serMul, fDerivSer_zero]

private lemma lamSer_eq {N : ℕ} (u v : Fin (N + 1) → ℝ) (n : ℕ) :
    lamSer u v n = fSer u n - serComp (fSer v) (XSer u v) n := by
  match n with
  | 0 => rw [lamSer_zero, fSer_zero, serComp_zero, fSer_zero, sub_self]
  | 1 => rw [lamSer_one, fSer_one, serComp_one, fSer_one, zero_mul, sub_self]
  | n + 2 =>
    rw [lamSer.eq_3]
    congr 1
    let l : ℕ → ℝ := fun k ↦ if k < n + 2 then lamSer u v k else 0
    let xS : ℕ → ℝ := fun m ↦ idSer m + serMul l (fDerivSer u) m
    have hxS0 : xS 0 = 0 := by simp [xS, idSer, serMul, fDerivSer_zero]
    refine serComp_congr_of_lt (fSer_zero v) (fSer_one v) hxS0 (XSer_zero u v) fun m hm ↦ ?_
    dsimp only [xS, XSer]
    congr 1
    exact serMul_congr
      (fun k hk ↦ by dsimp only [l]; simp [show k < n + 2 by omega])
      (fun _ _ ↦ rfl)

private lemma sSer_zero {N : ℕ} (u : Fin (N + 1) → ℝ) : sSer u 0 = 0 := by
  simp [sSer, serInteg]

private lemma sSer_one {N : ℕ} (u : Fin (N + 1) → ℝ) : sSer u 1 = 1 := by
  simp [sSer, serInteg, serComp_zero, sqrtSeries]

private lemma lamSer_diag {N : ℕ} (u : Fin (N + 1) → ℝ) : ∀ n, lamSer u u n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact lamSer_zero u u
    | 1 => exact lamSer_one u u
    | m + 2 =>
      rw [lamSer_eq]
      have hx : ∀ k < m + 2, XSer u u k = idSer k := by
        intro k hk
        unfold XSer
        have hmul : serMul (lamSer u u) (fDerivSer u) k = 0 := by
          rw [serMul_congr (a' := fun _ ↦ 0) (b' := fDerivSer u)
            (fun r hr ↦ ih r (by omega)) (fun _ _ ↦ rfl), serMul_zero_left]
        rw [hmul, add_zero]
      have hid0 : idSer 0 = 0 := by simp [idSer]
      rw [serComp_congr_of_lt (fSer_zero u) (fSer_one u) (XSer_zero u u) hid0 hx,
        serComp_idSer_right, sub_self]

private lemma XSer_diag {N : ℕ} (u : Fin (N + 1) → ℝ) (n : ℕ) : XSer u u n = idSer n := by
  unfold XSer
  have hmul : serMul (lamSer u u) (fDerivSer u) n = 0 := by
    rw [serMul_congr (a' := fun _ ↦ 0) (b' := fDerivSer u)
      (fun r _ ↦ lamSer_diag u r) (fun _ _ ↦ rfl), serMul_zero_left]
  rw [hmul, add_zero]

private lemma GSer_diag {N : ℕ} (u : Fin (N + 1) → ℝ) (n : ℕ) : GSer u u n = idSer n := by
  unfold GSer
  have hX : XSer u u = idSer := funext (XSer_diag u)
  rw [hX]
  have hinner : serComp idSer (serInv (sSer u)) = serInv (sSer u) :=
    funext (serComp_idSer_left (serInv_zero (sSer u)))
  rw [hinner]
  exact serComp_serInv (sSer_zero u) (sSer_one u) n

/-! ### Smoothness of the formal power series coefficients in the boundary jets -/

section Smoothness

private lemma contDiff_serMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℕ → ℝ} (ha : ∀ k, ContDiff ℝ ⊤ (fun p ↦ a p k))
    (hb : ∀ k, ContDiff ℝ ⊤ (fun p ↦ b p k)) (n : ℕ) :
    ContDiff ℝ ⊤ (fun p ↦ serMul (a p) (b p) n) := by
  unfold serMul
  exact ContDiff.sum fun k _ ↦ (ha k).mul (hb (n - k))

private lemma contDiff_serPow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : E → ℕ → ℝ} (hb : ∀ k, ContDiff ℝ ⊤ (fun p ↦ b p k)) :
    ∀ m n, ContDiff ℝ ⊤ (fun p ↦ serPow (b p) m n)
  | 0, _ => contDiff_const
  | m + 1, n => contDiff_serMul (contDiff_serPow hb m) hb n

private lemma contDiff_serComp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℕ → ℝ} (ha : ∀ k, ContDiff ℝ ⊤ (fun p ↦ a p k))
    (hb : ∀ k, ContDiff ℝ ⊤ (fun p ↦ b p k)) (n : ℕ) :
    ContDiff ℝ ⊤ (fun p ↦ serComp (a p) (b p) n) := by
  unfold serComp
  exact ContDiff.sum fun m _ ↦ (ha m).mul (contDiff_serPow hb m n)

private lemma contDiff_serInteg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → ℕ → ℝ} (ha : ∀ k, ContDiff ℝ ⊤ (fun p ↦ a p k)) (n : ℕ) :
    ContDiff ℝ ⊤ (fun p ↦ serInteg (a p) n) := by
  unfold serInteg
  split_ifs
  · exact contDiff_const
  · exact (ha (n - 1)).div_const (n : ℝ)

private lemma contDiff_serInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → ℕ → ℝ} (ha : ∀ k, ContDiff ℝ ⊤ (fun p ↦ a p k)) :
    ∀ n, ContDiff ℝ ⊤ (fun p ↦ serInv (a p) n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simpa [serInv_zero] using (contDiff_const : ContDiff ℝ ⊤ fun _ : E ↦ (0 : ℝ))
    | 1 => simpa [serInv_one] using (contDiff_const : ContDiff ℝ ⊤ fun _ : E ↦ (1 : ℝ))
    | m + 2 =>
      have hfn : (fun p ↦ serInv (a p) (m + 2)) =
          fun p ↦ -∑ i : Fin (m + 1), a p (i.val + 2) *
            serPow (fun k ↦ if k < m + 2 then serInv (a p) k else 0) (i.val + 2) (m + 2) := by
        funext p; rw [serInv.eq_3]
      rw [hfn]
      have hb : ∀ k, ContDiff ℝ ⊤ (fun p ↦ if k < m + 2 then serInv (a p) k else 0) := by
        intro k
        by_cases hk : k < m + 2
        · simpa [hk] using ih k hk
        · simpa [hk] using (contDiff_const : ContDiff ℝ ⊤ fun _ : E ↦ (0 : ℝ))
      exact
        (ContDiff.sum fun i _ ↦ (ha (i.val + 2)).mul (contDiff_serPow hb (i.val + 2) (m + 2))).neg

private lemma contDiff_fSer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {u : E → Fin (N + 1) → ℝ} (hu : ContDiff ℝ ⊤ u) (n : ℕ) :
    ContDiff ℝ ⊤ (fun p ↦ fSer (u p) n) := by
  unfold fSer
  split_ifs with h
  · have hcoord : ContDiff ℝ ⊤ (fun f : Fin (N + 1) → ℝ ↦ f ⟨n - 2, by omega⟩) :=
      contDiff_apply ℝ (fun _ : Fin (N + 1) ↦ ℝ) ⟨n - 2, by omega⟩
    exact (hcoord.comp hu).div_const _
  · exact contDiff_const

private lemma contDiff_fDerivSer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {u : E → Fin (N + 1) → ℝ} (hu : ContDiff ℝ ⊤ u) (n : ℕ) :
    ContDiff ℝ ⊤ (fun p ↦ fDerivSer (u p) n) :=
  contDiff_const.mul (contDiff_fSer hu (n + 1))

private lemma contDiff_lamSer {N : ℕ} :
    ∀ n, ContDiff ℝ ⊤ (fun p : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) ↦ lamSer p.1 p.2 n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simpa [lamSer_zero] using
        (contDiff_const : ContDiff ℝ ⊤ fun _ : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) ↦ (0 : ℝ))
    | 1 =>
      simpa [lamSer_one] using
        (contDiff_const : ContDiff ℝ ⊤ fun _ : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) ↦ (0 : ℝ))
    | m + 2 =>
      have hfn :
          (fun p : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) ↦ lamSer p.1 p.2 (m + 2)) =
            fun p ↦ fSer p.1 (m + 2) -
              serComp (fSer p.2)
                (fun r ↦ idSer r +
                  serMul (fun k ↦ if k < m + 2 then lamSer p.1 p.2 k else 0)
                    (fDerivSer p.1) r) (m + 2) := by
        funext p; rw [lamSer.eq_3]
      rw [hfn]
      have hl : ∀ k, ContDiff ℝ ⊤
          (fun p : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) ↦
            if k < m + 2 then lamSer p.1 p.2 k else 0) := by
        intro k
        by_cases hk : k < m + 2
        · simpa [hk] using ih k hk
        · simpa [hk] using
            (contDiff_const : ContDiff ℝ ⊤ fun _ : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) ↦ (0 : ℝ))
      have hx : ∀ r, ContDiff ℝ ⊤
          (fun p : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) ↦
            idSer r + serMul (fun k ↦ if k < m + 2 then lamSer p.1 p.2 k else 0)
              (fDerivSer p.1) r) := fun r ↦
        contDiff_const.add (contDiff_serMul hl (contDiff_fDerivSer contDiff_fst) r)
      exact (contDiff_fSer contDiff_fst (m + 2)).sub
        (contDiff_serComp (contDiff_fSer contDiff_snd) hx (m + 2))

private lemma contDiff_XSer {N : ℕ} (n : ℕ) :
    ContDiff ℝ ⊤ (fun p : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) ↦ XSer p.1 p.2 n) :=
  contDiff_const.add (contDiff_serMul contDiff_lamSer (contDiff_fDerivSer contDiff_fst) n)

private lemma contDiff_sSer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {u : E → Fin (N + 1) → ℝ} (hu : ContDiff ℝ ⊤ u) (n : ℕ) :
    ContDiff ℝ ⊤ (fun p ↦ sSer (u p) n) :=
  contDiff_serInteg (contDiff_serComp (a := fun _ k ↦ sqrtSeries k) (fun _ ↦ contDiff_const)
    (contDiff_serMul (contDiff_fDerivSer hu) (contDiff_fDerivSer hu))) n

private lemma contDiff_GSer {N : ℕ} (n : ℕ) :
    ContDiff ℝ ⊤ (fun p : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) ↦ GSer p.1 p.2 n) :=
  contDiff_serComp (contDiff_sSer contDiff_snd)
    (contDiff_serComp contDiff_XSer (contDiff_serInv (contDiff_sSer contDiff_fst))) n

end Smoothness

/-! ### Taylor expansion algebra at the origin -/

private def HasTaylorExpansion (N : ℕ) (h : ℝ → ℝ) (a : ℕ → ℝ) : Prop :=
  (fun x ↦ h x - ∑ i ∈ Finset.range (N + 1), a i * x ^ i) =o[𝓝 0] (fun x ↦ x ^ N)

private lemma isBigO_pow_of_ge {k n : ℕ} (h : k ≤ n) :
    (fun x : ℝ ↦ x ^ n) =O[𝓝 0] (fun x : ℝ ↦ x ^ k) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow,
    show n = (n - k) + k by omega, pow_add]
  have h1 : |x| ^ (n - k) ≤ 1 := by
    calc |x| ^ (n - k) ≤ 1 ^ (n - k) := pow_le_pow_left₀ (abs_nonneg x) hx.le _
      _ = 1 := one_pow _
  nlinarith [pow_nonneg (abs_nonneg x) k]

private lemma isLittleO_pow_of_lt {k n : ℕ} (h : k < n) :
    (fun x : ℝ ↦ x ^ n) =o[𝓝 0] (fun x : ℝ ↦ x ^ k) := by
  have hpow : (fun x : ℝ ↦ x ^ (n - k)) =o[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff]
    have ht : Tendsto (fun x : ℝ ↦ x ^ (n - k)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (n - k))) :=
      (continuous_pow (n - k)).continuousAt.tendsto
    rwa [zero_pow (by omega)] at ht
  have hmul := hpow.mul_isBigO (Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ k) (𝓝 0))
  refine hmul.congr' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ by ring)
  dsimp only
  rw [← pow_add, show (n - k) + k = n by omega]

private lemma eq_zero_of_const_mul_pow_isLittleO {c : ℝ} {k : ℕ}
    (h : (fun x : ℝ ↦ c * x ^ k) =o[𝓝 0] (fun x : ℝ ↦ x ^ k)) : c = 0 := by
  by_contra hc
  have hpos : 0 < |c| / 2 := half_pos (abs_pos.mpr hc)
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff.mp (h.bound hpos)
  have hhalf : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith
  have hb := hbound hhalf
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (half_pos hδ)] at hb
  have hpow_pos : 0 < (δ / 2) ^ k := pow_pos (half_pos hδ) k
  have hle : |c| ≤ |c| / 2 := le_of_mul_le_mul_right hb hpow_pos
  linarith [abs_pos.mpr hc]

private lemma hasTaylorExpansion_of_contDiffAt {N : ℕ} {h : ℝ → ℝ} (hf : ContDiffAt ℝ N h 0) :
    HasTaylorExpansion N h (fun i ↦ iteratedDeriv i h 0 / (i.factorial : ℝ)) := by
  obtain ⟨u, hu, hcd⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hu
  have htay := taylor_isLittleO (convex_ball (0 : ℝ) δ) (Metric.mem_ball_self hδ) (hcd.mono hsub)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hδ)] at htay
  refine htay.congr' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ by simp)
  dsimp only
  rw [taylor_within_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hδ), sub_zero,
    smul_eq_mul, div_eq_inv_mul]
  ring

private lemma HasTaylorExpansion.congr_eventuallyEq {N : ℕ} {h h' : ℝ → ℝ} {a : ℕ → ℝ}
    (hh : HasTaylorExpansion N h a) (heq : h =ᶠ[𝓝 0] h') :
    HasTaylorExpansion N h' a :=
  hh.congr' (heq.mono fun x hx ↦ by dsimp only; rw [hx]) EventuallyEq.rfl

private lemma HasTaylorExpansion.congr_coeff {N : ℕ} {h : ℝ → ℝ} {a b : ℕ → ℝ}
    (hh : HasTaylorExpansion N h a) (hab : ∀ i ≤ N, a i = b i) :
    HasTaylorExpansion N h b := by
  refine hh.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hab i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

private lemma HasTaylorExpansion.mono {M N : ℕ} {h : ℝ → ℝ} {a : ℕ → ℝ}
    (hh : HasTaylorExpansion N h a) (hMN : M ≤ N) :
    HasTaylorExpansion M h a := by
  have hsum_fn :
      (∑ i ∈ Finset.Ico (M + 1) (N + 1), fun x : ℝ ↦ a i * x ^ i) =o[𝓝 0] (fun x ↦ x ^ M) := by
    refine Asymptotics.IsLittleO.sum fun i hi ↦ ?_
    have him : M < i := by have := (Finset.mem_Ico.mp hi).1; omega
    exact (isLittleO_pow_of_lt him).const_mul_left (a i)
  have htail :
      (fun x : ℝ ↦ ∑ i ∈ Finset.Ico (M + 1) (N + 1), a i * x ^ i) =o[𝓝 0] (fun x ↦ x ^ M) :=
    hsum_fn.congr' (Eventually.of_forall fun x ↦ Finset.sum_apply x _ _) EventuallyEq.rfl
  have h1 : (fun x ↦ h x - ∑ i ∈ Finset.range (N + 1), a i * x ^ i) =o[𝓝 0] (fun x ↦ x ^ M) :=
    hh.trans_isBigO (isBigO_pow_of_ge hMN)
  refine (h1.add htail).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only
  have hsplit :
      ∑ i ∈ Finset.range (N + 1), a i * x ^ i =
        (∑ i ∈ Finset.range (M + 1), a i * x ^ i) +
          ∑ i ∈ Finset.Ico (M + 1) (N + 1), a i * x ^ i := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      have := Finset.mem_range.mp hi1; have := (Finset.mem_Ico.mp hi2).1; omega)]
    congr 1; ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hsplit]; ring

private lemma HasTaylorExpansion.unique {N : ℕ} {h : ℝ → ℝ} {a b : ℕ → ℝ}
    (ha : HasTaylorExpansion N h a) (hb : HasTaylorExpansion N h b) :
    ∀ k ≤ N, a k = b k := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hdiff :
        (fun x ↦ ∑ i ∈ Finset.range (k + 1), (b i - a i) * x ^ i) =o[𝓝 0] (fun x ↦ x ^ k) := by
      have hsub := (ha.mono hk).sub (hb.mono hk)
      refine hsub.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
      dsimp only
      rw [show (h x - ∑ i ∈ Finset.range (k + 1), a i * x ^ i) -
          (h x - ∑ i ∈ Finset.range (k + 1), b i * x ^ i) =
          (∑ i ∈ Finset.range (k + 1), b i * x ^ i) -
            ∑ i ∈ Finset.range (k + 1), a i * x ^ i by ring,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hterm : (fun x ↦ (b k - a k) * x ^ k) =o[𝓝 0] (fun x ↦ x ^ k) := by
      refine hdiff.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
      dsimp only
      rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      rw [ih i hik (le_trans hik.le hk), sub_self, zero_mul]
    linarith [eq_zero_of_const_mul_pow_isLittleO hterm]

private lemma HasTaylorExpansion.isBigO_one {N : ℕ} {h : ℝ → ℝ} {a : ℕ → ℝ}
    (hh : HasTaylorExpansion N h a) : h =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have h0 : HasTaylorExpansion 0 h a := hh.mono (Nat.zero_le N)
  have htend : Tendsto h (𝓝 0) (𝓝 (a 0)) := by
    have ho : (fun x ↦ h x - a 0) =o[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
      simpa [HasTaylorExpansion] using h0
    rw [Asymptotics.isLittleO_one_iff] at ho
    exact tendsto_sub_nhds_zero_iff.mp ho
  exact htend.isBigO_one ℝ

private lemma hasTaylorExpansion_const (N : ℕ) (c : ℝ) :
    HasTaylorExpansion N (fun _ ↦ c) (fun n ↦ if n = 0 then c else 0) := by
  have hzero : (fun x : ℝ ↦ c - ∑ i ∈ Finset.range (N + 1), (if i = 0 then c else 0) * x ^ i) =
      fun _ ↦ 0 := by
    funext x
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  rw [HasTaylorExpansion, hzero]
  exact Asymptotics.isLittleO_zero _ _

private lemma hasTaylorExpansion_id (N : ℕ) : HasTaylorExpansion N id idSer := by
  cases N with
  | zero =>
    have hfn : (fun x : ℝ ↦ id x - ∑ i ∈ Finset.range 1, idSer i * x ^ i) = id := by
      funext x; simp [idSer]
    rw [HasTaylorExpansion, hfn]
    simpa [Asymptotics.isLittleO_one_iff] using
      (continuous_id.continuousAt.tendsto : Tendsto (fun x : ℝ ↦ x) (𝓝 0) (𝓝 0))
  | succ m =>
    have hzero : (fun x : ℝ ↦ id x - ∑ i ∈ Finset.range (m + 2), idSer i * x ^ i) =
        fun _ ↦ 0 := by
      funext x
      rw [Finset.sum_eq_single 1]
      · simp [idSer]
      · intro i _ hi; simp [idSer, hi]
      · intro h1; exact False.elim (h1 (Finset.mem_range.mpr (by omega)))
    rw [HasTaylorExpansion, hzero]
    exact Asymptotics.isLittleO_zero _ _

private lemma HasTaylorExpansion.add {N : ℕ} {f g : ℝ → ℝ} {a b : ℕ → ℝ}
    (hf : HasTaylorExpansion N f a) (hg : HasTaylorExpansion N g b) :
    HasTaylorExpansion N (fun x ↦ f x + g x) (fun n ↦ a n + b n) := by
  refine (Asymptotics.IsLittleO.add hf hg).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only
  simp only [add_mul, Finset.sum_add_distrib]; ring

private lemma HasTaylorExpansion.sub {N : ℕ} {f g : ℝ → ℝ} {a b : ℕ → ℝ}
    (hf : HasTaylorExpansion N f a) (hg : HasTaylorExpansion N g b) :
    HasTaylorExpansion N (fun x ↦ f x - g x) (fun n ↦ a n - b n) := by
  refine (Asymptotics.IsLittleO.sub hf hg).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only
  simp only [sub_mul, Finset.sum_sub_distrib]; ring

private lemma HasTaylorExpansion.mul {N : ℕ} {f g : ℝ → ℝ} {a b : ℕ → ℝ}
    (hf : HasTaylorExpansion N f a) (hg : HasTaylorExpansion N g b) :
    HasTaylorExpansion N (fun x ↦ f x * g x) (serMul a b) := by
  let P : ℝ → ℝ := fun x ↦ ∑ i ∈ Finset.range (N + 1), a i * x ^ i
  let Q : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.range (N + 1), b j * x ^ j
  let R : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range (N + 1), serMul a b k * x ^ k
  have hP_bdd : P =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hcont : Continuous P := by fun_prop
    exact hcont.continuousAt.tendsto.isBigO_one ℝ
  have h1 : (fun x ↦ (f x - P x) * g x) =o[𝓝 0] (fun x ↦ x ^ N) := by
    simpa using hf.mul_isBigO hg.isBigO_one
  have h2 : (fun x ↦ P x * (g x - Q x)) =o[𝓝 0] (fun x ↦ x ^ N) := by
    simpa using hP_bdd.mul_isLittleO hg
  have h3 : (fun x ↦ P x * Q x - R x) =o[𝓝 0] (fun x ↦ x ^ N) := by
    have hexp : ∀ x : ℝ, P x * Q x - R x =
        ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ ¬ p.1 + p.2 ≤ N),
          (a p.1 * b p.2) * x ^ (p.1 + p.2) := by
      intro x
      have hPQ : P x * Q x =
          ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
            (a p.1 * b p.2) * x ^ (p.1 + p.2) := by
        dsimp only [P, Q]
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_congr rfl fun p _ ↦ by rw [pow_add]; ring
      have hlow :
          ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ p.1 + p.2 ≤ N),
            (a p.1 * b p.2) * x ^ (p.1 + p.2) = R x := by
        dsimp only [R, serMul]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_sigma' (Finset.range (N + 1)) (fun k ↦ Finset.range (k + 1))
          (fun k i ↦ a i * b (k - i) * x ^ k)]
        refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · intro p₁ _ p₂ _ heq
          have h1 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Sigma.fst heq
          have h2 : p₁.1 = p₂.1 := by
            have := congrArg Sigma.snd heq; simpa using this
          exact Prod.ext h2 (by omega)
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_range] at hq
          refine ⟨(q.2, q.1 - q.2), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
          · exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
        · intro p _
          dsimp; rw [Nat.add_sub_cancel_left]
      rw [hPQ, ← Finset.sum_filter_add_sum_filter_not _ (fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ N), hlow]
      ring
    have htail_fn :
        (∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ ¬ p.1 + p.2 ≤ N),
          fun x : ℝ ↦ (a p.1 * b p.2) * x ^ (p.1 + p.2)) =o[𝓝 0] (fun x ↦ x ^ N) := by
      refine Asymptotics.IsLittleO.sum fun p hp ↦ ?_
      have hgt : N < p.1 + p.2 := by
        have := (Finset.mem_filter.mp hp).2; omega
      exact (isLittleO_pow_of_lt hgt).const_mul_left (a p.1 * b p.2)
    have htail :
        (fun x : ℝ ↦
          ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ ¬ p.1 + p.2 ≤ N),
            (a p.1 * b p.2) * x ^ (p.1 + p.2)) =o[𝓝 0] (fun x ↦ x ^ N) :=
      htail_fn.congr' (Eventually.of_forall fun x ↦ Finset.sum_apply x _ _) EventuallyEq.rfl
    exact htail.congr' (Eventually.of_forall fun x ↦ (hexp x).symm) EventuallyEq.rfl
  refine ((h1.add h2).add h3).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only [P, Q, R]; ring

private lemma HasTaylorExpansion.pow {N : ℕ} {g : ℝ → ℝ} {b : ℕ → ℝ}
    (hg : HasTaylorExpansion N g b) :
    ∀ m, HasTaylorExpansion N (fun x ↦ g x ^ m) (serPow b m)
  | 0 => by simpa [serPow] using hasTaylorExpansion_const N 1
  | m + 1 => by
    simpa only [pow_succ, serPow] using (hg.pow m).mul hg

private lemma HasTaylorExpansion.comp {N : ℕ} {f g : ℝ → ℝ} {a b : ℕ → ℝ}
    (hf : HasTaylorExpansion N f a) (hg : HasTaylorExpansion N g b) (hb0 : b 0 = 0) :
    HasTaylorExpansion N (fun x ↦ f (g x)) (serComp a b) := by
  cases N with
  | zero =>
    have hf0 : Tendsto f (𝓝 0) (𝓝 (a 0)) := by
      have ho : (fun y ↦ f y - a 0) =o[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
        simpa [HasTaylorExpansion] using hf
      exact tendsto_sub_nhds_zero_iff.mp ((Asymptotics.isLittleO_one_iff ℝ).mp ho)
    have hg0 : Tendsto g (𝓝 0) (𝓝 0) := by
      have ho : (fun x ↦ g x - 0) =o[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
        simpa [HasTaylorExpansion, hb0] using hg
      exact tendsto_sub_nhds_zero_iff.mp ((Asymptotics.isLittleO_one_iff ℝ).mp ho)
    have hcomp : Tendsto (fun x ↦ f (g x) - a 0) (𝓝 0) (𝓝 0) :=
      tendsto_sub_nhds_zero_iff.mpr (hf0.comp hg0)
    rw [HasTaylorExpansion]
    simpa [serComp_zero, Asymptotics.isLittleO_one_iff] using hcomp
  | succ m =>
    have hg_lin : g =O[𝓝 0] (fun x : ℝ ↦ x) := by
      have hrem : (fun x ↦ g x - ∑ i ∈ Finset.range (m + 2), b i * x ^ i) =O[𝓝 0] (fun x ↦ x) :=
        hg.isBigO.trans (by simpa using isBigO_pow_of_ge (k := 1) (n := m + 1) (by omega))
      have hsum_fn : (∑ i ∈ Finset.range (m + 2), fun x : ℝ ↦ b i * x ^ i) =O[𝓝 0] (fun x ↦ x) := by
        refine Asymptotics.IsBigO.sum fun i _ ↦ ?_
        cases i with
        | zero =>
          simp only [hb0, zero_mul]
          exact Asymptotics.isBigO_zero _ _
        | succ k =>
          have h := isBigO_pow_of_ge (k := 1) (n := k + 1) (by omega)
          simp only [pow_one] at h
          exact h.const_mul_left _
      have hsum : (fun x ↦ ∑ i ∈ Finset.range (m + 2), b i * x ^ i) =O[𝓝 0] (fun x ↦ x) :=
        hsum_fn.congr' (Eventually.of_forall fun x ↦ Finset.sum_apply x _ _) EventuallyEq.rfl
      exact (hrem.add hsum).congr'
        (Eventually.of_forall fun x ↦ by dsimp only; ring) EventuallyEq.rfl
    have hg0 : Tendsto g (𝓝 0) (𝓝 0) := by
      have ho : (fun x ↦ g x - 0) =o[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
        simpa [HasTaylorExpansion, hb0] using hg.mono (Nat.zero_le (m + 1))
      exact tendsto_sub_nhds_zero_iff.mp ((Asymptotics.isLittleO_one_iff ℝ).mp ho)
    have h1 :
        (fun x ↦ f (g x) - ∑ k ∈ Finset.range (m + 2), a k * g x ^ k) =o[𝓝 0]
          (fun x ↦ x ^ (m + 1)) :=
      (hf.comp_tendsto hg0).trans_isBigO (hg_lin.pow (m + 1))
    have h2 :
        (fun x ↦ ∑ k ∈ Finset.range (m + 2), a k * g x ^ k -
            ∑ r ∈ Finset.range (m + 2), serComp a b r * x ^ r) =o[𝓝 0]
          (fun x ↦ x ^ (m + 1)) := by
      have hsum_fn :
          (∑ k ∈ Finset.range (m + 2), fun x : ℝ ↦
              a k * (g x ^ k - ∑ r ∈ Finset.range (m + 2), serPow b k r * x ^ r)) =o[𝓝 0]
            (fun x ↦ x ^ (m + 1)) :=
        Asymptotics.IsLittleO.sum fun k _ ↦ (hg.pow k).const_mul_left (a k)
      have hsum :
          (fun x ↦ ∑ k ∈ Finset.range (m + 2),
              a k * (g x ^ k - ∑ r ∈ Finset.range (m + 2), serPow b k r * x ^ r)) =o[𝓝 0]
            (fun x ↦ x ^ (m + 1)) :=
        hsum_fn.congr' (Eventually.of_forall fun x ↦ Finset.sum_apply x _ _) EventuallyEq.rfl
      refine hsum.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
      dsimp only
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_le : r ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      dsimp only [serComp]
      rw [Finset.sum_mul]
      have hsplit :
          ∑ k ∈ Finset.range (m + 2), a k * (serPow b k r * x ^ r) =
            ∑ k ∈ Finset.range (r + 1), a k * (serPow b k r * x ^ r) := by
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_).symm
        have hrk : r < k := by
          have := Finset.mem_range.not.mp hk; omega
        rw [serPow_eq_zero_of_lt hb0 hrk, zero_mul, mul_zero]
      rw [hsplit]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    exact (h1.add h2).congr' (Eventually.of_forall fun x ↦ by dsimp only; ring) EventuallyEq.rfl

private lemma hasTaylorExpansion_sqrtOneAdd (N : ℕ) :
    HasTaylorExpansion N (fun t : ℝ ↦ Real.sqrt (1 + t)) sqrtSeries := by
  have hcd : ContDiffAt ℝ N (fun t : ℝ ↦ Real.sqrt (1 + t)) 0 :=
    (contDiffAt_const.add contDiffAt_id).sqrt (by norm_num)
  let c : ℕ → ℝ := fun i ↦ iteratedDeriv i (fun t : ℝ ↦ Real.sqrt (1 + t)) 0 / (i.factorial : ℝ)
  have hc : HasTaylorExpansion N (fun t : ℝ ↦ Real.sqrt (1 + t)) c :=
    hasTaylorExpansion_of_contDiffAt hcd
  have hsq : HasTaylorExpansion N (fun t : ℝ ↦ 1 + t) (serMul c c) := by
    refine (hc.mul hc).congr_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    exact Real.mul_self_sqrt (by linarith [(abs_lt.mp ht).1])
  have hlin : HasTaylorExpansion N (fun t : ℝ ↦ 1 + t)
      (fun n ↦ (if n = 0 then 1 else 0) + idSer n) :=
    (hasTaylorExpansion_const N 1).add (hasTaylorExpansion_id N)
  have hmul_eq : ∀ n ≤ N, serMul c c n = (if n = 0 then 1 else 0) + idSer n :=
    hsq.unique hlin
  have hc0 : c 0 = 1 := by simp [c]
  have heq : ∀ n ≤ N, c n = sqrtSeries n := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => rw [hc0, sqrtSeries]
      | succ m =>
        have hm := hmul_eq (m + 1) hn
        rw [serMul_split_succ, hc0, one_mul, mul_one] at hm
        have hsum :
            ∑ i : Fin m, c (i.val + 1) * c (m - i.val) =
              ∑ i : Fin m, sqrtSeries (i.val + 1) * sqrtSeries (m - i.val) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ih (i.val + 1) (by omega) (by omega), ih (m - i.val) (by omega) (by omega)]
        rw [hsum] at hm
        rw [sqrtSeries]
        have hrhs : (if m + 1 = 0 then (1 : ℝ) else 0) + idSer (m + 1) =
            if m = 0 then 1 else 0 := by
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add, idSer]
          by_cases hm0 : m = 0 <;> simp [hm0]
        linarith
  exact hc.congr_coeff heq

/-! ### Exact identification of transition Taylor coefficients with `jetTaylorCoeffMap` -/

private lemma hasTaylorExpansion_f (G : NestedConvexGraphs) (k j : ℕ)
    (hf : ContDiffAt ℝ (j + 2 : ℕ) (G.f k) 0) :
    HasTaylorExpansion j (G.f k) (fSer (boundaryJet (j + 2) (G.f k))) := by
  have h0 := (hasTaylorExpansion_of_contDiffAt hf).mono (show j ≤ j + 2 by omega)
  refine h0.congr_coeff fun n hn ↦ ?_
  match n with
  | 0 => simp [fSer_zero, G.value_zero k]
  | 1 => simp [fSer_one, iteratedDeriv_one, G.deriv_zero k]
  | m + 2 =>
    have hcond : 2 ≤ m + 2 ∧ m + 2 ≤ j + 2 := by omega
    simp only [fSer, hcond, and_self, ↓reduceDIte, boundaryJet_apply]
    have hidx : (⟨m + 2 - 2, by omega⟩ : Fin (j + 2 - 1)).val + 2 = m + 2 := by dsimp; omega
    rw [hidx]

private lemma hasTaylorExpansion_deriv_f (G : NestedConvexGraphs) (k j : ℕ)
    (hf : ContDiffAt ℝ (j + 2 : ℕ) (G.f k) 0) :
    HasTaylorExpansion j (deriv (G.f k)) (fDerivSer (boundaryJet (j + 2) (G.f k))) := by
  have hf' : ContDiffAt ℝ (j + 1 : ℕ) (deriv (G.f k)) 0 := hf.derivWithin (by norm_cast)
  have h0 := (hasTaylorExpansion_of_contDiffAt hf').mono (show j ≤ j + 1 by omega)
  refine h0.congr_coeff fun n hn ↦ ?_
  rw [← iteratedDeriv_succ']
  cases n with
  | zero => simp [fDerivSer_zero, iteratedDeriv_one, G.deriv_zero k]
  | succ m =>
    have hcond : 2 ≤ m + 2 ∧ m + 2 ≤ j + 2 := by omega
    simp only [fDerivSer, fSer, hcond, and_self, ↓reduceDIte, boundaryJet_apply]
    have hsub : m + 2 - 2 + 2 = m + 2 := by omega
    have hfac : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ (m + 1), Nat.cast_mul]
    rw [hsub, hfac]
    have hpos : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hpos]

private lemma hasTaylorExpansion_signedArclength (G : NestedConvexGraphs) (k j : ℕ)
    (hf : ContDiffAt ℝ (j + 2 : ℕ) (G.f k) 0) :
    HasTaylorExpansion j (signedArclength (G.f k)) (sSer (boundaryJet (j + 2) (G.f k))) := by
  set u := boundaryJet (j + 2) (G.f k)
  have hs_cd : ContDiffAt ℝ (j + 2 : ℕ) (signedArclength (G.f k)) 0 :=
    contDiffAt_signedArclength_zero G k (m := j + 1) hf
  have hs'_cd : ContDiffAt ℝ (j + 1 : ℕ) (deriv (signedArclength (G.f k))) 0 :=
    hs_cd.derivWithin (by norm_cast)
  have hderiv_f := hasTaylorExpansion_deriv_f G k j hf
  have hsq : HasTaylorExpansion j (fun x ↦ deriv (G.f k) x ^ 2)
      (serMul (fDerivSer u) (fDerivSer u)) := by
    simpa only [sq] using hderiv_f.mul hderiv_f
  have hmul0 : serMul (fDerivSer u) (fDerivSer u) 0 = 0 := by
    simp [serMul, fDerivSer_zero]
  have hsqrt : HasTaylorExpansion j (fun x ↦ Real.sqrt (1 + deriv (G.f k) x ^ 2))
      (serComp sqrtSeries (serMul (fDerivSer u) (fDerivSer u))) :=
    (hasTaylorExpansion_sqrtOneAdd j).comp hsq hmul0
  have hcont_f' : ContinuousOn (deriv (G.f k)) (Set.Ioo (-G.ρ₀) G.ρ₀) :=
    ((G.smooth k).deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).continuousOn
  have hev : (fun x ↦ Real.sqrt (1 + deriv (G.f k) x ^ 2)) =ᶠ[𝓝 0]
      deriv (signedArclength (G.f k)) := by
    have h0 : (0 : ℝ) ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := ⟨neg_lt_zero.mpr G.hρ₀, G.hρ₀⟩
    filter_upwards [isOpen_Ioo.mem_nhds h0] with x hx
    exact (hasDerivAt_signedArclength G.hρ₀ hcont_f' hx).deriv.symm
  have hs'_tay := hsqrt.congr_eventuallyEq hev
  have hs'_eq : ∀ m ≤ j,
      iteratedDeriv m (deriv (signedArclength (G.f k))) 0 / (m.factorial : ℝ) =
        serComp sqrtSeries (serMul (fDerivSer u) (fDerivSer u)) m :=
    ((hasTaylorExpansion_of_contDiffAt hs'_cd).mono (show j ≤ j + 1 by omega)).unique hs'_tay
  have hs_tay := (hasTaylorExpansion_of_contDiffAt hs_cd).mono (show j ≤ j + 2 by omega)
  refine hs_tay.congr_coeff fun n hn ↦ ?_
  cases n with
  | zero => simp [sSer_zero]
  | succ m =>
    rw [iteratedDeriv_succ']
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac, ← div_div, div_right_comm, hs'_eq m (by omega)]
    simp [sSer, serInteg]

private lemma hasTaylorExpansion_arclengthInv (G : NestedConvexGraphs) (k j : ℕ)
    (hf : ContDiffAt ℝ (j + 2 : ℕ) (G.f k) 0) :
    HasTaylorExpansion j (G.arclengthInv k) (serInv (sSer (boundaryJet (j + 2) (G.f k)))) := by
  set u := boundaryJet (j + 2) (G.f k)
  have hinv_cd : ContDiffAt ℝ (j + 2 : ℕ) (G.arclengthInv k) 0 :=
    contDiffAt_arclengthInv_zero G k (m := j + 1) hf
  let b : ℕ → ℝ := fun i ↦ iteratedDeriv i (G.arclengthInv k) 0 / (i.factorial : ℝ)
  have hb : HasTaylorExpansion j (G.arclengthInv k) b :=
    (hasTaylorExpansion_of_contDiffAt hinv_cd).mono (show j ≤ j + 2 by omega)
  have hb0 : b 0 = 0 := by simp [b]
  have hs := hasTaylorExpansion_signedArclength G k j hf
  have hcomp : HasTaylorExpansion j id (serComp (sSer u) b) := by
    refine (hs.comp hb hb0).congr_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) G.r₀_pos] with s hs_ball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs_ball
    exact signedArclength_arclengthInv G k (mem_arclength_image_of_abs_le_r₀ G k hs_ball.le)
  have hcomp_eq : ∀ n ≤ j, serComp (sSer u) b n = idSer n :=
    hcomp.unique (hasTaylorExpansion_id j)
  refine hb.congr_coeff ?_
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rw [hb0, serInv_zero]
    | 1 =>
      have h1 := hcomp_eq 1 hn
      rw [serComp_one _ _, sSer_one, one_mul, idSer, ite_eq_left rfl] at h1
      rw [h1, serInv_one]
    | m + 2 =>
      have hm := hcomp_eq (m + 2) hn
      rw [serComp_add_two, sSer_one, one_mul, idSer, ite_eq_right (by omega)] at hm
      have hsum :
          ∑ i : Fin (m + 1), sSer u (i.val + 2) * serPow b (i.val + 2) (m + 2) =
            ∑ i : Fin (m + 1), sSer u (i.val + 2) *
              serPow (serInv (sSer u)) (i.val + 2) (m + 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        exact serPow_congr_of_zero hb0 (serInv_zero (sSer u)) fun r hr ↦
          ih r (by omega) (by omega)
      rw [hsum] at hm
      rw [serInv_add_two]
      linarith

private lemma hasTaylorExpansion_normalTargetX (G : NestedConvexGraphs) (k j : ℕ)
    (hf₀ : ContDiffAt ℝ (j + 2 : ℕ) (G.f k) 0)
    (hf₁ : ContDiffAt ℝ (j + 2 : ℕ) (G.f (k + 1)) 0) :
    HasTaylorExpansion j (G.normalTargetX k)
      (XSer (boundaryJet (j + 2) (G.f k)) (boundaryJet (j + 2) (G.f (k + 1)))) := by
  set u := boundaryJet (j + 2) (G.f k)
  set v := boundaryJet (j + 2) (G.f (k + 1))
  have hlam_cd : ContDiffAt ℝ (j + 1 : ℕ) (G.normalParam k) 0 :=
    contDiffAt_normalParam_zero G k (m := j + 1) (by omega) hf₀ hf₁
  let l : ℕ → ℝ := fun i ↦ iteratedDeriv i (G.normalParam k) 0 / (i.factorial : ℝ)
  have hl : HasTaylorExpansion j (G.normalParam k) l :=
    (hasTaylorExpansion_of_contDiffAt hlam_cd).mono (show j ≤ j + 1 by omega)
  have hf₀_tay := hasTaylorExpansion_f G k j hf₀
  have hf₁_tay := hasTaylorExpansion_f G (k + 1) j hf₁
  have hf₀'_tay := hasTaylorExpansion_deriv_f G k j hf₀
  let xC : ℕ → ℝ := fun n ↦ idSer n + serMul l (fDerivSer u) n
  have hX : HasTaylorExpansion j (G.normalTargetX k) xC := by
    have hfn : (fun x ↦ id x + G.normalParam k x * deriv (G.f k) x) = G.normalTargetX k :=
      funext fun x ↦ (normalTargetX_def G k x).symm
    exact ((hasTaylorExpansion_id j).add (hl.mul hf₀'_tay)).congr_eventuallyEq
      (Eventually.of_forall fun x ↦ congrFun hfn x)
  have hxC0 : xC 0 = 0 := by simp [xC, idSer, serMul, fDerivSer_zero]
  have hlam_rhs : HasTaylorExpansion j (G.normalParam k)
      (fun n ↦ fSer u n - serComp (fSer v) xC n) := by
    refine (hf₀_tay.sub (hf₁_tay.comp hX hxC0)).congr_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) G.r₀_pos] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    have heq := normalParam_eq_graph G k hx.le
    rw [normalTargetX_def]; linarith
  have hl_eq : ∀ n ≤ j, l n = fSer u n - serComp (fSer v) xC n := hl.unique hlam_rhs
  have hl_match : ∀ n ≤ j, l n = lamSer u v n := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 =>
        rw [hl_eq 0 hn, fSer_zero, serComp_zero, fSer_zero, sub_self, lamSer_zero]
      | 1 =>
        rw [hl_eq 1 hn, fSer_one, serComp_one, fSer_one, zero_mul, sub_self, lamSer_one]
      | m + 2 =>
        rw [hl_eq (m + 2) hn, lamSer_eq]
        congr 1
        refine serComp_congr_of_lt (fSer_zero v) (fSer_one v) hxC0 (XSer_zero u v) fun r hr ↦ ?_
        dsimp only [xC, XSer]
        congr 1
        exact serMul_congr (fun i hi ↦ ih i (by omega) (by omega)) (fun _ _ ↦ rfl)
  refine hX.congr_coeff fun n hn ↦ ?_
  dsimp only [xC, XSer]
  congr 1
  exact serMul_congr (fun i hi ↦ hl_match i (by omega)) (fun _ _ ↦ rfl)

/-! ### Universal smooth jet map, diagonal vanishing, and Lipschitz bounds -/

/-- Universal smooth (in fact polynomial) map producing the `j`-th Taylor coefficient of
`G_k(s) - s` from the nontrivial `(j + 2)`-jets `(J_0^{j+2} f_k, J_0^{j+2} f_{k+1})` at `0`. -/
noncomputable def jetTaylorCoeffMap (j : ℕ)
    (p : (Fin (j + 1) → ℝ) × (Fin (j + 1) → ℝ)) : ℝ :=
  GSer p.1 p.2 j - idSer j

/-- The universal jet coefficient map `jetTaylorCoeffMap j` is infinitely differentiable
(in fact real-analytic / polynomial) on `(Fin (j + 1) → ℝ) × (Fin (j + 1) → ℝ)`. -/
theorem contDiff_jetTaylorCoeffMap (j : ℕ) :
    ContDiff ℝ ⊤ (jetTaylorCoeffMap j) :=
  (contDiff_GSer j).sub contDiff_const

/-- Purely algebraic diagonal vanishing: `jetTaylorCoeffMap j (u, u) = 0` for every jet vector
`u : Fin (j + 1) → ℝ`. -/
@[simp]
theorem jetTaylorCoeffMap_diag (j : ℕ) (u : Fin (j + 1) → ℝ) :
    jetTaylorCoeffMap j (u, u) = 0 := by
  rw [jetTaylorCoeffMap, GSer_diag, sub_self]

/-- Exact Taylor coefficient identification: whenever `G.f k` and `G.f (k + 1)` are `C^{j + 2}`
at `0`, the `j`-th Taylor coefficient of `G_k(s) - s` equals `jetTaylorCoeffMap j` evaluated on
their `(j + 2)`-jets at `0`. -/
theorem transitionTaylorCoeff_eq_jetTaylorCoeffMap (G : NestedConvexGraphs) (k j : ℕ)
    (hf₀ : ContDiffAt ℝ (j + 2 : ℕ) (G.f k) 0)
    (hf₁ : ContDiffAt ℝ (j + 2 : ℕ) (G.f (k + 1)) 0) :
    G.transitionTaylorCoeff k j =
      jetTaylorCoeffMap j (boundaryJet (j + 2) (G.f k), boundaryJet (j + 2) (G.f (k + 1))) := by
  set u := boundaryJet (j + 2) (G.f k)
  set v := boundaryJet (j + 2) (G.f (k + 1))
  have hinv := hasTaylorExpansion_arclengthInv G k j hf₀
  have hX := hasTaylorExpansion_normalTargetX G k j hf₀ hf₁
  have hs₁ := hasTaylorExpansion_signedArclength G (k + 1) j hf₁
  have hG : HasTaylorExpansion j (G.scalarTransition k) (GSer u v) := by
    have hcomp := hs₁.comp (hX.comp hinv (serInv_zero (sSer u)))
      (by rw [serComp_zero, XSer_zero])
    exact hcomp.congr_eventuallyEq (Eventually.of_forall fun s ↦ (scalarTransition_def G k s).symm)
  have hdef : HasTaylorExpansion j (fun s ↦ G.scalarTransition k s - s)
      (fun n ↦ GSer u v n - idSer n) :=
    hG.sub (hasTaylorExpansion_id j)
  have hcd : ContDiffAt ℝ (j + 1 : ℕ) (G.scalarTransition k) 0 :=
    contDiffAt_scalarTransition_zero G k (m := j + 1) (by omega) hf₀ hf₁
  have hcd_sub : ContDiffAt ℝ j (fun s ↦ G.scalarTransition k s - s) 0 :=
    (hcd.of_le (by norm_cast; omega)).sub contDiffAt_id
  have huniq := (hasTaylorExpansion_of_contDiffAt hcd_sub).unique hdef j le_rfl
  rw [transitionTaylorCoeff_def, jetTaylorCoeffMap]
  exact huniq

/-- Finite-order diagonal vanishing for consecutive boundary graphs: if `G.f k` and `G.f (k + 1)`
are `C^{j + 2}` at `0` and have the same `(j + 2)`-jet at `0`, then the `j`-th Taylor coefficient
of `G_k(s) - s` vanishes. -/
theorem transitionTaylorCoeff_eq_zero_of_boundaryJet_eq (G : NestedConvexGraphs) (k j : ℕ)
    (hf₀ : ContDiffAt ℝ (j + 2 : ℕ) (G.f k) 0)
    (hf₁ : ContDiffAt ℝ (j + 2 : ℕ) (G.f (k + 1)) 0)
    (hjet : boundaryJet (j + 2) (G.f (k + 1)) = boundaryJet (j + 2) (G.f k)) :
    G.transitionTaylorCoeff k j = 0 := by
  rw [transitionTaylorCoeff_eq_jetTaylorCoeffMap G k j hf₀ hf₁, hjet, jetTaylorCoeffMap_diag]

/-- Uniform Lipschitz jet bound for `jetTaylorCoeffMap j` on any closed jet ball of radius `B`:
there exists `C ≥ 0` such that `|jetTaylorCoeffMap j (u, v)| ≤ C * ‖v - u‖` for all
`u v : Fin (j + 1) → ℝ` with `‖u‖ ≤ B` and `‖v‖ ≤ B`. -/
theorem abs_jetTaylorCoeffMap_le (j : ℕ) (B : ℝ) :
    ∃ C ≥ 0, ∀ u v : Fin (j + 1) → ℝ, ‖u‖ ≤ B → ‖v‖ ≤ B →
      |jetTaylorCoeffMap j (u, v)| ≤ C * ‖v - u‖ := by
  let S : Set ((Fin (j + 1) → ℝ) × (Fin (j + 1) → ℝ)) :=
    Metric.closedBall 0 B ×ˢ Metric.closedBall 0 B
  have hconv : Convex ℝ S := (convex_closedBall 0 B).prod (convex_closedBall 0 B)
  have hcomp : IsCompact S := (isCompact_closedBall 0 B).prod (isCompact_closedBall 0 B)
  obtain ⟨K, hK⟩ :=
    (contDiff_jetTaylorCoeffMap j).contDiffOn.exists_lipschitzOnWith (by simp) hconv hcomp
  refine ⟨(K : ℝ), K.coe_nonneg, fun u v hu hv ↦ ?_⟩
  have huv_mem : (u, v) ∈ S := by
    refine ⟨?_, ?_⟩ <;> simpa [Metric.mem_closedBall, dist_zero_right]
  have huu_mem : (u, u) ∈ S := by
    refine ⟨?_, ?_⟩ <;> simpa [Metric.mem_closedBall, dist_zero_right]
  have hlip := hK.dist_le_mul (u, v) huv_mem (u, u) huu_mem
  rw [Real.dist_eq, jetTaylorCoeffMap_diag, sub_zero, Prod.dist_eq, dist_self,
    max_eq_right dist_nonneg, dist_eq_norm] at hlip
  exact hlip

/-- Uniform Lipschitz jet bound for the Taylor coefficients `G.transitionTaylorCoeff k j` along a
uniformly jet-bounded family of nested convex boundary graphs. -/
theorem abs_transitionTaylorCoeff_le (G : NestedConvexGraphs) (j : ℕ) {B : ℝ}
    (hreg : ∀ k, ContDiffAt ℝ (j + 2 : ℕ) (G.f k) 0)
    (hbdd : ∀ k, ‖boundaryJet (j + 2) (G.f k)‖ ≤ B) :
    ∃ C ≥ 0, ∀ k, |G.transitionTaylorCoeff k j| ≤
      C * ‖boundaryJet (j + 2) (G.f (k + 1)) - boundaryJet (j + 2) (G.f k)‖ := by
  obtain ⟨C, hC, hbound⟩ := abs_jetTaylorCoeffMap_le j B
  refine ⟨C, hC, fun k ↦ ?_⟩
  rw [transitionTaylorCoeff_eq_jetTaylorCoeffMap G k j (hreg k) (hreg (k + 1))]
  exact hbound (boundaryJet (j + 2) (G.f k)) (boundaryJet (j + 2) (G.f (k + 1)))
    (hbdd k) (hbdd (k + 1))

/-- Smooth jet dependence, diagonal vanishing, and uniform Lipschitz jet bound for every Taylor
coefficient of `G_k - Id`: for each order `j : ℕ`, there exists a smooth function
`Φ : (Fin (j + 1) → ℝ) × (Fin (j + 1) → ℝ) → ℝ` vanishing on the diagonal that produces
`G.transitionTaylorCoeff k j` from
`(boundaryJet (j + 2) (G.f k), boundaryJet (j + 2) (G.f (k + 1)))`
whenever `G.f k` and `G.f (k + 1)` are `C^{j + 2}` at `0`, and satisfies the uniform Lipschitz
bound `|Φ (u, v)| ≤ C * ‖v - u‖` on every bounded jet ball of radius `B`. -/
theorem jet_diagonal_vanishing (j : ℕ) :
    ∃ Φ : (Fin (j + 1) → ℝ) × (Fin (j + 1) → ℝ) → ℝ,
      ContDiff ℝ ⊤ Φ ∧
      (∀ u, Φ (u, u) = 0) ∧
      (∀ (G : NestedConvexGraphs) (k : ℕ),
        ContDiffAt ℝ (j + 2 : ℕ) (G.f k) 0 →
        ContDiffAt ℝ (j + 2 : ℕ) (G.f (k + 1)) 0 →
        G.transitionTaylorCoeff k j =
          Φ (boundaryJet (j + 2) (G.f k), boundaryJet (j + 2) (G.f (k + 1)))) ∧
      (∀ B : ℝ, ∃ C ≥ 0,
        (∀ u v : Fin (j + 1) → ℝ, ‖u‖ ≤ B → ‖v‖ ≤ B → |Φ (u, v)| ≤ C * ‖v - u‖) ∧
        (∀ G : NestedConvexGraphs,
          (∀ k, ContDiffAt ℝ (j + 2 : ℕ) (G.f k) 0) →
          (∀ k, ‖boundaryJet (j + 2) (G.f k)‖ ≤ B) →
          ∀ k, |G.transitionTaylorCoeff k j| ≤
            C * ‖boundaryJet (j + 2) (G.f (k + 1)) - boundaryJet (j + 2) (G.f k)‖)) := by
  refine ⟨jetTaylorCoeffMap j, contDiff_jetTaylorCoeffMap j, jetTaylorCoeffMap_diag j,
    fun G k hf₀ hf₁ ↦ transitionTaylorCoeff_eq_jetTaylorCoeffMap G k j hf₀ hf₁, fun B ↦ ?_⟩
  obtain ⟨C, hC, hbound⟩ := abs_jetTaylorCoeffMap_le j B
  refine ⟨C, hC, hbound, fun G hreg hbdd k ↦ ?_⟩
  rw [transitionTaylorCoeff_eq_jetTaylorCoeffMap G k j (hreg k) (hreg (k + 1))]
  exact hbound _ _ (hbdd k) (hbdd (k + 1))

/-- Vanishing of transition Taylor coefficients under jet convergence: if every `G.f k` is
`C^{j + 2}` at `0` and the `(j + 2)`-jets `boundaryJet (j + 2) (G.f k)` converge as `k → ∞`,
then `G.transitionTaylorCoeff k j → 0`. -/
theorem tendsto_transitionTaylorCoeff_zero_of_tendsto_jet (G : NestedConvexGraphs) (j : ℕ)
    (hreg : ∀ k, ContDiffAt ℝ (j + 2 : ℕ) (G.f k) 0)
    (hconv : ∃ v_lim, Tendsto (fun k ↦ boundaryJet (j + 2) (G.f k)) atTop (𝓝 v_lim)) :
    Tendsto (fun k ↦ G.transitionTaylorCoeff k j) atTop (𝓝 0) := by
  obtain ⟨v_lim, hv⟩ := hconv
  have hv_next : Tendsto (fun k ↦ boundaryJet (j + 2) (G.f (k + 1))) atTop (𝓝 v_lim) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hv
  have hpair :
      Tendsto (fun k ↦ (boundaryJet (j + 2) (G.f k), boundaryJet (j + 2) (G.f (k + 1))))
        atTop (𝓝 (v_lim, v_lim)) :=
    hv.prodMk_nhds hv_next
  have hlim :
      Tendsto (fun k ↦ jetTaylorCoeffMap j
          (boundaryJet (j + 2) (G.f k), boundaryJet (j + 2) (G.f (k + 1))))
        atTop (𝓝 (jetTaylorCoeffMap j (v_lim, v_lim))) :=
    ((contDiff_jetTaylorCoeffMap j).continuous.continuousAt.tendsto).comp hpair
  rw [jetTaylorCoeffMap_diag] at hlim
  exact hlim.congr fun k ↦
    (transitionTaylorCoeff_eq_jetTaylorCoeffMap G k j (hreg k) (hreg (k + 1))).symm

end Papers.arxiv_2604_09872

end
