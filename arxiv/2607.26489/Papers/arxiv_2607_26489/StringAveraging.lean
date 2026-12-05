module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kay Barshad, Yair Censor, "A new theorem of
   alternatives leading to sufficient conditions for the superiorization guarantee question of
   Dynamic String-Averaging in the inconsistent case", arXiv:2607.26489,
   https://arxiv.org/abs/2607.26489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26489.Operators

import PaperLib.Optimization.QuasiFejer.QuasiFejer
import Mathlib.Algebra.Order.Chebyshev

/-!
# Dynamic String-Averaging Operators, Limsup-Admissibility, and Convergence

This module formalizes the Section 2 Dynamic String-Averaging (GDSA) framework, $\limsup$-
admissibility, quantitative dissipation inequalities, and weak/strong convergence and bounded
perturbation resilience theorems of Barshad and Censor (*"A new theorem of alternatives leading to
sufficient conditions for the superiorization guarantee question of Dynamic String-Averaging in
the inconsistent case"*, `arXiv:2607.26489`), proved in Lean under standard Lean axioms over
`Mathlib`, `TauCeti`, `PaperLib`, and `Papers.«arxiv-2607.26489».Operators`:

- **Set-sequence limsup and GDSA operators**: `setSeqLimsup`, `stringOp`, `stringAvgOp`,
  `gdsaMaxLen`, `gdsaRho`, `opLimsupSet`, `commonFixedSet`, and `limsupFixedSet`.
- **$\limsup$-admissibility**: `IsLimsupAdmissible`, coincidence of `limsupFixedSet` and
  `commonFixedSet` under admissibility, constant-sequence admissibility, shift invariance, and
  tail admissibility for finite-range operator sequences.
- **Quantitative dissipation and nonexpansiveness**: sharp squared-norm dissipation bounds for
  string operators `stringOp`, string-averaging operators `stringAvgOp`, and their
  Krasnosel'skii relaxations, establishing nonexpansiveness of the relaxed GDSA step operators.
- **Unperturbed and superiorized GDSA algorithms**: `gdsaStepOp`, `gdsaSeq`, `supGDSADir`,
  `IsSubgradSelection`, `canonicalSubgradSelection`, `supGDSAInner`, `supGDSAVec`, `supGDSASeq`,
  and the exact identification of `supGDSASeq` with `perturbedAlgoIter` under bounded subgradient
  perturbations.
- **Convergence, perturbation resilience, and parameter specializations**: weak convergence,
  strong convergence under approximate shrinking and bounded regularity, weak and strong bounded
  perturbation resilience for GDSA, specializations to $2(\mathcal{M}+1)^{-1}$-relaxed firmly
  nonexpansive operators ($\rho = 1$), general nonexpansive operators ($\rho = 0$), and
  finite-dimensional spaces, together with weak and strong convergence of superiorized GDSA.

## Main declarations

All declarations live in `Papers.«arxiv-2607.26489»`:

- Set-sequence limsup & GDSA sets: `setSeqLimsup`, `stringOp`, `stringAvgOp`, `gdsaMaxLen`,
  `gdsaRho`, `opLimsupSet`, `commonFixedSet`, `limsupFixedSet`, `finite_range_sigma_strings`,
  `finite_range_stringAvgOp` (with `_def`/`_apply`/`mem_*` APIs).
- Limsup-admissibility: `IsLimsupAdmissible`, `IsLimsupAdmissible.limsupFixedSet_eq_commonFixedSet`,
  `isLimsupAdmissible_const`, `opLimsupSet_shift`, `limsupFixedSet_shift`,
  `IsLimsupAdmissible.shift`, `exists_shift_isLimsupAdmissible_of_finite_range`,
  `exists_shift_isLimsupAdmissible_stringAvgOp`.
- Quantitative dissipation & nonexpansiveness: `norm_stringOp_sub_sq_add_mul_le`,
  `norm_stringAvgOp_sub_sq_add_rho_le`, `isNonexpansive_stringAvgOp`,
  `norm_krasnoselskiiAvg_stringAvgOp_sub_sq_add_le`, `isNonexpansive_relax_stringAvgOp`.
- Unperturbed & superiorized GDSA algorithms: `gdsaStepOp`, `gdsaSeq`, `supGDSADir`,
  `IsSubgradSelection`, `canonicalSubgradSelection`, `supGDSAInner`, `supGDSAVec`, `supGDSASeq`,
  `isBoundedPerturbation_supGDSA`, `supGDSASeq_eq_perturbedAlgoIter`.
- Convergence, resilience & specializations: `gdsaSeq_tendsto_weak`, `gdsaSeq_tendsto_strong`,
  `perturbedAlgoIter_gdsaStepOp_tendsto_weak`, `gdsaStepOp_isWeaklyBoundedPerturbationResilient`,
  `perturbedAlgoIter_gdsaStepOp_tendsto_strong`, `gdsaStepOp_isBoundedPerturbationResilient`,
  `gdsaRho_eq_one_of_two_div_succ_maxLen`, `gdsaRho_eq_one_of_le`,
  `isRelaxedFirmlyNonexpansive_two_of_isNonexpansive`, `gdsaRho_eq_zero_of_two`,
  `gdsaSeq_tendsto_strong_of_finiteDimensional`,
  `gdsaStepOp_isBoundedPerturbationResilient_of_finiteDimensional`, `supGDSASeq_tendsto_weak`,
  `supGDSASeq_tendsto_strong`.

## Source correspondence

Anchored to `thrm-alt-kb-yc-kb-yc-13072026.tex`, Section 2
(lines 528–745):

- Set-sequence limsup and GDSA setting (lines 528–565): `setSeqLimsup`, `stringOp`,
  `stringAvgOp`, `gdsaMaxLen`, `gdsaRho`, `opLimsupSet`, `commonFixedSet`, `limsupFixedSet`,
  `finite_range_sigma_strings`.
- Definition 2.16 (`\label{def:admis}`): `IsLimsupAdmissible`,
  `IsLimsupAdmissible.limsupFixedSet_eq_commonFixedSet`, `isLimsupAdmissible_const`.
- Remark 2.17 (`\label{rem:admiss}`) & Remark 2.18 (lines 596–613): `opLimsupSet_shift`,
  `limsupFixedSet_shift`, `IsLimsupAdmissible.shift`, `finite_range_stringAvgOp`,
  `exists_shift_isLimsupAdmissible_of_finite_range`,
  `exists_shift_isLimsupAdmissible_stringAvgOp`.
- Lemma 2.19 (`\label{lem:relax_output}`): `isNonexpansive_relax_stringAvgOp`.
- Algorithm 2.20 (`\label{alg:GDSA}`): `gdsaStepOp`, `gdsaSeq`.
- Algorithm 2.21 (`\label{supGDSA}`, `\label{eq:-6}`): `supGDSADir`, `IsSubgradSelection`,
  `canonicalSubgradSelection`, `supGDSAInner`, `supGDSAVec`, `supGDSASeq`,
  `isBoundedPerturbation_supGDSA`, `supGDSASeq_eq_perturbedAlgoIter`.
- Theorem 2.22 (`\label{thm_conv}`): `gdsaSeq_tendsto_weak`, `gdsaSeq_tendsto_strong`,
  `gdsaStepOp_isWeaklyBoundedPerturbationResilient`, `gdsaStepOp_isBoundedPerturbationResilient`.
- Remark 2.23 (`\label{4.10}`): `gdsaRho_eq_one_of_two_div_succ_maxLen`, `gdsaRho_eq_one_of_le`,
  `isRelaxedFirmlyNonexpansive_two_of_isNonexpansive`, `gdsaRho_eq_zero_of_two`,
  `gdsaSeq_tendsto_strong_of_finiteDimensional`,
  `gdsaStepOp_isBoundedPerturbationResilient_of_finiteDimensional`.
- Corollary 2.24 (`\label{basic cor}`): `supGDSASeq_tendsto_weak`, `supGDSASeq_tendsto_strong`.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2607_26489

/-! ### Set-Sequence Limsup and GDSA Operators -/

section SetSeqLimsupAndGDSA

/-- The set-theoretic limit superior $\limsup_{k\to\infty} A_k = \bigcap_{n=0}^\infty
\bigcup_{k=n}^\infty A_k$ of a sequence of sets $A : \mathbb{N} \to \mathrm{Set}\,\alpha$. -/
def setSeqLimsup {α : Type*} (A : ℕ → Set α) : Set α := ⋂ n : ℕ, ⋃ k ≥ n, A k
/-- Definitional equality for `setSeqLimsup`. -/
theorem setSeqLimsup_def {α : Type*} (A : ℕ → Set α) :
    setSeqLimsup A = ⋂ n : ℕ, ⋃ k ≥ n, A k := rfl
/-- Membership characterization for `setSeqLimsup`: $x \in \limsup_{k\to\infty} A_k$ if and only
if $x \in A_k$ for infinitely many $k$. -/
@[simp, grind =] theorem mem_setSeqLimsup_iff {α : Type*} {A : ℕ → Set α} {x : α} :
    x ∈ setSeqLimsup A ↔ ∀ n : ℕ, ∃ k ≥ n, x ∈ A k := by simp [setSeqLimsup]
/-- Membership characterization for `setSeqLimsup` of singleton sets $\{S_k\}$. -/
theorem mem_setSeqLimsup_singleton_iff {α : Type*} {S : ℕ → α} {x : α} :
    x ∈ setSeqLimsup (fun k ↦ {S k}) ↔ ∀ n : ℕ, ∃ k ≥ n, S k = x := by
  simp [mem_setSeqLimsup_iff, eq_comm]
/-- The string operator $V[t] = U_{t(r-1)} \circ \cdots \circ U_{t(1)} \circ U_{t(0)}$ for a
finite family of operators $U : \mathrm{Fin}\,m \to H \to H$ and a string
$t : \mathrm{Fin}\,r \to \mathrm{Fin}\,m$, applied right-to-left starting at index $0$. -/
def stringOp {H : Type*} {m r : ℕ} (U : Fin m → H → H) (t : Fin r → Fin m) : H → H :=
  match r with
  | 0 => fun x ↦ x
  | d + 1 => fun x ↦ U (t (Fin.last d)) (stringOp U (t ∘ Fin.castSucc) x)
/-- Base case of `stringOp` for empty strings ($r = 0$). -/
theorem stringOp_zero {H : Type*} {m : ℕ} (U : Fin m → H → H) (t : Fin 0 → Fin m) (x : H) :
    stringOp U t x = x := rfl
/-- Recursive step of `stringOp` for strings of length $d + 1$. -/
theorem stringOp_succ {H : Type*} {m d : ℕ} (U : Fin m → H → H) (t : Fin (d + 1) → Fin m)
    (x : H) :
    stringOp U t x = U (t (Fin.last d)) (stringOp U (t ∘ Fin.castSucc) x) := rfl
/-- Evaluation of `stringOp` on a length-one string: $V[t](x) = U_{t(0)}(x)$. -/
@[simp] theorem stringOp_one {H : Type*} {m : ℕ} (U : Fin m → H → H) (t : Fin 1 → Fin m) (x : H) :
    stringOp U t x = U (t 0) x := rfl
/-- Every string operator formed from nonexpansive operators is nonexpansive. -/
theorem isNonexpansive_stringOp {H : Type*} [SeminormedAddCommGroup H] {m r : ℕ}
    {U : Fin m → H → H} (hU : ∀ i, IsNonexpansive (U i)) (t : Fin r → Fin m) :
    IsNonexpansive (stringOp U t) := by
  induction r with
  | zero => intro x y; simp [stringOp_zero]
  | succ d ih =>
    intro x y; rw [stringOp_succ, stringOp_succ]
    exact (hU (t (Fin.last d)) _ _).trans (ih (t ∘ Fin.castSucc) x y)
/-- The string-averaging operator $T_{(\Omega, \omega)}(x) = \sum_{t \in \Omega} \omega(t)
V[t](x)$ over a finite set of strings $\Omega$ with weight function $\omega$. -/
def stringAvgOp {H : Type*} [AddCommMonoid H] [Module ℝ H] {m r : ℕ}
    (U : Fin m → H → H) (Ω : Finset (Fin r → Fin m)) (ω : (Fin r → Fin m) → ℝ) : H → H :=
  fun x ↦ ∑ t ∈ Ω, ω t • stringOp U t x
/-- Definitional equality for `stringAvgOp`. -/
theorem stringAvgOp_def {H : Type*} [AddCommMonoid H] [Module ℝ H] {m r : ℕ}
    (U : Fin m → H → H) (Ω : Finset (Fin r → Fin m)) (ω : (Fin r → Fin m) → ℝ) :
    stringAvgOp U Ω ω = fun x ↦ ∑ t ∈ Ω, ω t • stringOp U t x := rfl
/-- Pointwise evaluation formula for `stringAvgOp`. -/
@[simp, grind =] theorem stringAvgOp_apply {H : Type*} [AddCommMonoid H] [Module ℝ H] {m r : ℕ}
    (U : Fin m → H → H) (Ω : Finset (Fin r → Fin m)) (ω : (Fin r → Fin m) → ℝ) (x : H) :
    stringAvgOp U Ω ω x = ∑ t ∈ Ω, ω t • stringOp U t x := rfl
/-- The maximum string length $\mathcal{M} = \sup_{k \in \mathbb{N}} q_k$ of a string-length
sequence $q : \mathbb{N} \to \mathbb{N}$. -/
noncomputable def gdsaMaxLen (q : ℕ → ℕ) : ℕ := sSup (Set.range q)
/-- Definitional equality for `gdsaMaxLen`. -/
theorem gdsaMaxLen_def (q : ℕ → ℕ) : gdsaMaxLen q = sSup (Set.range q) := rfl
/-- Every value $q_k$ is bounded above by `gdsaMaxLen q` when $q$ is bounded above. -/
theorem le_gdsaMaxLen {q : ℕ → ℕ} (hq : BddAbove (Set.range q)) (k : ℕ) :
    q k ≤ gdsaMaxLen q := le_csSup hq (Set.mem_range_self k)
/-- For a bounded sequence $q : \mathbb{N} \to \mathbb{N}$, `gdsaMaxLen q` is attained in
`Set.range q`. -/
theorem gdsaMaxLen_mem_range {q : ℕ → ℕ} (hq : BddAbove (Set.range q)) :
    gdsaMaxLen q ∈ Set.range q := Nat.sSup_mem (Set.range_nonempty q) hq
/-- If $q$ is bounded above and $q_0 > 0$, then `0 < gdsaMaxLen q`. -/
theorem gdsaMaxLen_pos {q : ℕ → ℕ} (hq0 : 0 < q 0) (hq : BddAbove (Set.range q)) :
    0 < gdsaMaxLen q := lt_of_lt_of_le hq0 (le_gdsaMaxLen hq 0)
/-- The GDSA relaxation bound $\rho_{\{U_i\}_{i=1}^m} = \min\{\mathcal{M}^{-1}
\min_i (2 - \alpha_i)\alpha_i^{-1},\, 1\}$ for $m > 0$ (and $0$ when $m = 0$). -/
noncomputable def gdsaRho {m : ℕ} (α : Fin m → ℝ) (q : ℕ → ℕ) : ℝ := by
  classical
  exact if h : (Finset.univ : Finset (Fin m)).Nonempty then
    min ((gdsaMaxLen q : ℝ)⁻¹ * Finset.univ.inf' h (fun i ↦ (2 - α i) * (α i)⁻¹)) 1
  else 0
/-- Definitional equality for `gdsaRho`. -/
theorem gdsaRho_def {m : ℕ} (α : Fin m → ℝ) (q : ℕ → ℕ) :
    gdsaRho α q = by
      classical
      exact if h : (Finset.univ : Finset (Fin m)).Nonempty then
        min ((gdsaMaxLen q : ℝ)⁻¹ * Finset.univ.inf' h (fun i ↦ (2 - α i) * (α i)⁻¹)) 1
      else 0 := rfl
/-- Formula for `gdsaRho` when $0 < m$. -/
theorem gdsaRho_eq {m : ℕ} (hm : 0 < m) (α : Fin m → ℝ) (q : ℕ → ℕ) :
    gdsaRho α q =
      min ((gdsaMaxLen q : ℝ)⁻¹ *
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
          (fun i ↦ (2 - α i) * (α i)⁻¹)) 1 := by
  classical
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
  change (if h : (Finset.univ : Finset (Fin m)).Nonempty then
    min ((gdsaMaxLen q : ℝ)⁻¹ * Finset.univ.inf' h (fun i ↦ (2 - α i) * (α i)⁻¹)) 1 else 0) = _
  rw [dite_eq_left hne]
/-- Upper bound `gdsaRho α q ≤ 1`. -/
theorem gdsaRho_le_one {m : ℕ} (α : Fin m → ℝ) (q : ℕ → ℕ) : gdsaRho α q ≤ 1 := by
  classical
  change (if h : (Finset.univ : Finset (Fin m)).Nonempty then
    min ((gdsaMaxLen q : ℝ)⁻¹ * Finset.univ.inf' h (fun i ↦ (2 - α i) * (α i)⁻¹)) 1 else 0) ≤ 1
  split_ifs
  · exact min_le_right _ _
  · exact zero_le_one
/-- Nonnegativity `0 ≤ gdsaRho α q` whenever $\alpha_i \in (0, 2]$ for all $i$. -/
theorem gdsaRho_nonneg {m : ℕ} {α : Fin m → ℝ} (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 2)
    (q : ℕ → ℕ) : 0 ≤ gdsaRho α q := by
  classical
  change 0 ≤ (if h : (Finset.univ : Finset (Fin m)).Nonempty then
    min ((gdsaMaxLen q : ℝ)⁻¹ * Finset.univ.inf' h (fun i ↦ (2 - α i) * (α i)⁻¹)) 1 else 0)
  split_ifs with h
  · refine le_min (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_) zero_le_one
    exact Finset.le_inf' h _ fun i _ ↦
      mul_nonneg (sub_nonneg.mpr (hα i).2) (inv_nonneg.mpr (hα i).1.le)
  · exact le_rfl
/-- The asymptotic operator set $I = \limsup_{k\to\infty} \{T_k\}$ of an operator sequence
$T : \mathbb{N} \to H \to H$. -/
def opLimsupSet {H : Type*} (T : ℕ → H → H) : Set (H → H) := setSeqLimsup (fun k ↦ {T k})
/-- Definitional equality for `opLimsupSet`. -/
theorem opLimsupSet_def {H : Type*} (T : ℕ → H → H) :
    opLimsupSet T = setSeqLimsup (fun k ↦ {T k}) := rfl
/-- Membership characterization for `opLimsupSet`: $S \in I$ if and only if $T_k = S$ for
infinitely many $k$. -/
@[simp, grind =] theorem mem_opLimsupSet_iff {H : Type*} {T : ℕ → H → H} {S : H → H} :
    S ∈ opLimsupSet T ↔ ∀ n : ℕ, ∃ k ≥ n, T k = S := mem_setSeqLimsup_singleton_iff
/-- The common fixed-point set $F = \bigcap_{k=0}^\infty \mathrm{Fix}(T_k)$ of an operator
sequence $T : \mathbb{N} \to H \to H$. -/
def commonFixedSet {H : Type*} (T : ℕ → H → H) : Set H := ⋂ k : ℕ, Function.fixedPoints (T k)
/-- Definitional equality for `commonFixedSet`. -/
theorem commonFixedSet_def {H : Type*} (T : ℕ → H → H) :
    commonFixedSet T = ⋂ k : ℕ, Function.fixedPoints (T k) := rfl
/-- Membership characterization for `commonFixedSet`. -/
@[simp, grind =] theorem mem_commonFixedSet_iff {H : Type*} {T : ℕ → H → H} {x : H} :
    x ∈ commonFixedSet T ↔ ∀ k : ℕ, T k x = x := by simp [commonFixedSet, Function.IsFixedPt]
/-- The asymptotic common fixed-point set $C = \bigcap_{S \in I} \mathrm{Fix}(S)$ over all
operators $S \in \limsup_{k\to\infty} \{T_k\}$. -/
def limsupFixedSet {H : Type*} (T : ℕ → H → H) : Set H :=
  ⋂ S ∈ opLimsupSet T, Function.fixedPoints S
/-- Definitional equality for `limsupFixedSet`. -/
theorem limsupFixedSet_def {H : Type*} (T : ℕ → H → H) :
    limsupFixedSet T = ⋂ S ∈ opLimsupSet T, Function.fixedPoints S := rfl
/-- Membership characterization for `limsupFixedSet`. -/
@[simp, grind =] theorem mem_limsupFixedSet_iff {H : Type*} {T : ℕ → H → H} {x : H} :
    x ∈ limsupFixedSet T ↔ ∀ S ∈ opLimsupSet T, S x = x := by
  simp [limsupFixedSet, Function.IsFixedPt]
/-- When `opLimsupSet T = ∅`, `limsupFixedSet T = Set.univ`. -/
@[simp] theorem limsupFixedSet_of_empty {H : Type*} {T : ℕ → H → H} (h : opLimsupSet T = ∅) :
    limsupFixedSet T = Set.univ := by simp [limsupFixedSet, h]

end SetSeqLimsupAndGDSA

/-! ### Limsup-Admissibility -/

section LimsupAdmissible

/-- An operator sequence $T : \mathbb{N} \to H \to H$ is *$\limsup$-admissible* if every term
$T_k$ belongs to $I = \limsup_{k\to\infty} \{T_k\}$ and every $S \in I$ recurs within bounded
windows of length $M_S > 0$. -/
def IsLimsupAdmissible {H : Type*} (T : ℕ → H → H) : Prop :=
  Set.range T ⊆ opLimsupSet T ∧
    ∀ S ∈ opLimsupSet T, ∃ M > 0, ∀ k : ℕ, ∃ n ∈ Finset.Ico k (k + M), T n = S

/-- Definitional equality for `IsLimsupAdmissible`. -/
theorem isLimsupAdmissible_def {H : Type*} (T : ℕ → H → H) :
    IsLimsupAdmissible T =
      (Set.range T ⊆ opLimsupSet T ∧
        ∀ S ∈ opLimsupSet T, ∃ M > 0, ∀ k : ℕ, ∃ n ∈ Finset.Ico k (k + M), T n = S) := rfl

/-- Characterization of `IsLimsupAdmissible`. -/
@[simp, grind =]
theorem isLimsupAdmissible_iff {H : Type*} {T : ℕ → H → H} :
    IsLimsupAdmissible T ↔
      Set.range T ⊆ opLimsupSet T ∧
        ∀ S ∈ opLimsupSet T, ∃ M > 0, ∀ k : ℕ, ∃ n ∈ Finset.Ico k (k + M), T n = S := Iff.rfl

/-- Under $\limsup$-admissibility, the asymptotic fixed-point set `limsupFixedSet T` equals
`commonFixedSet T`. -/
theorem IsLimsupAdmissible.limsupFixedSet_eq_commonFixedSet {H : Type*} {T : ℕ → H → H}
    (h : IsLimsupAdmissible T) : limsupFixedSet T = commonFixedSet T := by
  ext x; simp only [mem_limsupFixedSet_iff, mem_commonFixedSet_iff]
  refine ⟨fun hx k ↦ hx (T k) (h.1 (Set.mem_range_self k)), fun hx S hS ↦ ?_⟩
  obtain ⟨n, -, hn⟩ := mem_opLimsupSet_iff.mp hS 0
  rw [← hn]; exact hx n

/-- Every constant operator sequence `fun _ ↦ S` is $\limsup$-admissible, with
`opLimsupSet = {S}` and `limsupFixedSet = Function.fixedPoints S`. -/
theorem isLimsupAdmissible_const {H : Type*} (S : H → H) :
    IsLimsupAdmissible (fun _ : ℕ ↦ S) ∧
      opLimsupSet (fun _ : ℕ ↦ S) = {S} ∧
      limsupFixedSet (fun _ : ℕ ↦ S) = Function.fixedPoints S := by
  have hop : opLimsupSet (fun _ : ℕ ↦ S) = {S} := by
    ext R; rw [mem_opLimsupSet_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ (h 0).choose_spec.2.symm, fun h n ↦ ⟨n, le_rfl, h.symm⟩⟩
  have hadm : IsLimsupAdmissible (fun _ : ℕ ↦ S) := ⟨by rintro R ⟨_, rfl⟩; simp [hop],
    fun R hR ↦ by
      rw [hop, Set.mem_singleton_iff] at hR
      exact ⟨1, zero_lt_one, fun k ↦ ⟨k, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self k⟩, hR.symm⟩⟩⟩
  have hfix : limsupFixedSet (fun _ : ℕ ↦ S) = Function.fixedPoints S := by
    rw [hadm.limsupFixedSet_eq_commonFixedSet]
    ext x; simp [mem_commonFixedSet_iff, Function.IsFixedPt]
  exact ⟨hadm, hop, hfix⟩

/-- Index shifting leaves `opLimsupSet` invariant. -/
theorem opLimsupSet_shift {H : Type*} (T : ℕ → H → H) (k₀ : ℕ) :
    opLimsupSet (fun k ↦ T (k₀ + k)) = opLimsupSet T := by
  ext S; simp only [mem_opLimsupSet_iff]
  refine ⟨fun h n ↦ ?_, fun h n ↦ ?_⟩
  · obtain ⟨k, hk, hTk⟩ := h n; exact ⟨k₀ + k, le_add_of_nonneg_of_le (Nat.zero_le k₀) hk, hTk⟩
  · obtain ⟨k, hk, hTk⟩ := h (k₀ + n)
    exact ⟨k - k₀, by omega, by rwa [Nat.add_sub_of_le (le_trans (Nat.le_add_right k₀ n) hk)]⟩

/-- Index shifting leaves `limsupFixedSet` invariant. -/
theorem limsupFixedSet_shift {H : Type*} (T : ℕ → H → H) (k₀ : ℕ) :
    limsupFixedSet (fun k ↦ T (k₀ + k)) = limsupFixedSet T := by
  rw [limsupFixedSet_def, limsupFixedSet_def, opLimsupSet_shift]

/-- Any shifted tail `fun k ↦ T (k₀ + k)` of a $\limsup$-admissible sequence remains
$\limsup$-admissible. -/
theorem IsLimsupAdmissible.shift {H : Type*} {T : ℕ → H → H} (h : IsLimsupAdmissible T)
    (k₀ : ℕ) : IsLimsupAdmissible (fun k ↦ T (k₀ + k)) := by
  refine ⟨by rintro S ⟨k, rfl⟩; rw [opLimsupSet_shift]; exact h.1 (Set.mem_range_self _), ?_⟩
  intro S hS; rw [opLimsupSet_shift] at hS
  obtain ⟨M, hM, hwin⟩ := h.2 S hS
  refine ⟨M, hM, fun k ↦ ?_⟩
  obtain ⟨n, hn, hTn⟩ := hwin (k₀ + k); rw [Finset.mem_Ico] at hn
  refine ⟨n - k₀, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  dsimp only; rwa [Nat.add_sub_of_le (le_trans (Nat.le_add_right k₀ k) hn.1)]

/-- If `T : ℕ → H → H` has finite range and satisfies the bounded recurrence window condition on
`opLimsupSet T`, then some tail `fun k ↦ T (k₀ + k)` is $\limsup$-admissible. -/
theorem exists_shift_isLimsupAdmissible_of_finite_range {H : Type*} {T : ℕ → H → H}
    (hfin : (Set.range T).Finite)
    (hwin : ∀ S ∈ opLimsupSet T, ∃ M > 0, ∀ k : ℕ, ∃ n ∈ Finset.Ico k (k + M), T n = S) :
    ∃ k₀ : ℕ, IsLimsupAdmissible (fun k ↦ T (k₀ + k)) := by
  classical
  let A : Set (H → H) := Set.range T \ opLimsupSet T
  have hAfin : A.Finite := hfin.sdiff
  have hex : ∀ S : A, ∃ N : ℕ, ∀ k ≥ N, T k ≠ S.1 := fun S ↦ by
    have hnot : S.1 ∉ opLimsupSet T := S.2.2
    rw [mem_opLimsupSet_iff] at hnot; push Not at hnot; exact hnot
  choose N hN using hex
  let k₀ : ℕ := hAfin.toFinset.attach.sup fun S ↦ N ⟨S.1, hAfin.mem_toFinset.mp S.2⟩
  refine ⟨k₀, ?_, ?_⟩
  · rintro S ⟨k, rfl⟩; rw [opLimsupSet_shift]; by_contra hnot
    let S' : hAfin.toFinset := ⟨T (k₀ + k), hAfin.mem_toFinset.mpr ⟨Set.mem_range_self _, hnot⟩⟩
    have hk₀_ge : N ⟨S'.1, hAfin.mem_toFinset.mp S'.2⟩ ≤ k₀ :=
      Finset.le_sup (f := fun S : hAfin.toFinset ↦ N ⟨S.1, hAfin.mem_toFinset.mp S.2⟩)
        (Finset.mem_attach _ S')
    exact hN ⟨S'.1, hAfin.mem_toFinset.mp S'.2⟩ (k₀ + k) (hk₀_ge.trans (Nat.le_add_right k₀ k)) rfl
  · intro S hS; rw [opLimsupSet_shift] at hS
    obtain ⟨M, hM, hwinS⟩ := hwin S hS
    refine ⟨M, hM, fun k ↦ ?_⟩
    obtain ⟨n, hn, hTn⟩ := hwinS (k₀ + k); rw [Finset.mem_Ico] at hn
    refine ⟨n - k₀, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    dsimp only; rwa [Nat.add_sub_of_le (le_trans (Nat.le_add_right k₀ k) hn.1)]

/-- When $\{q_k\}_{k=0}^\infty$ is bounded above, the family of length-tagged string sets
`⟨q k, Ω k⟩` attains only finitely many distinct values. -/
theorem finite_range_sigma_strings {m : ℕ} {q : ℕ → ℕ}
    (Ω : ∀ k, Finset (Fin (q k) → Fin m)) (hq_bdd : BddAbove (Set.range q)) :
    (Set.range fun k : ℕ ↦ (⟨q k, Ω k⟩ : Σ r : ℕ, Finset (Fin r → Fin m))).Finite := by
  obtain ⟨M, hM⟩ := hq_bdd
  let emb : (Σ r : Fin (M + 1), Finset (Fin r.val → Fin m)) → Σ r : ℕ, Finset (Fin r → Fin m) :=
    fun p ↦ ⟨p.1.val, p.2⟩
  refine (Set.finite_range emb).subset ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨⟨⟨q k, Nat.lt_succ_of_le (hM ⟨k, rfl⟩)⟩, Ω k⟩, rfl⟩

/-- When $\{q_k\}_{k=0}^\infty$ is bounded above and the weights $\{\omega_k(t)\}_{t \in \Omega_k}$
attain only finitely many real values across $k \in \mathbb{N}$, the sequence of string-averaging
operators `fun k ↦ stringAvgOp U (Ω k) (ω k)` has finite range. -/
theorem finite_range_stringAvgOp {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {m : ℕ} (U : Fin m → H → H) {q : ℕ → ℕ} (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) (hq_bdd : BddAbove (Set.range q))
    (hω_fin : (⋃ k : ℕ, (ω k) '' (Ω k : Set (Fin (q k) → Fin m))).Finite) :
    (Set.range fun k ↦ stringAvgOp U (Ω k) (ω k)).Finite := by
  classical
  obtain ⟨M, hM⟩ := hq_bdd
  let W : Set ℝ := ⋃ k : ℕ, (ω k) '' (Ω k : Set (Fin (q k) → Fin m))
  have : Finite W := hω_fin
  let eval : (Σ r : Fin (M + 1), (Fin r.val → Fin m) → Option W) → H → H :=
    fun p x ↦ ∑ t : Fin p.1.val → Fin m,
      match p.2 t with | some w => (w : ℝ) • stringOp U t x | none => 0
  refine (Set.finite_range eval).subset ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨⟨⟨q k, Nat.lt_succ_of_le (hM ⟨k, rfl⟩)⟩, fun t ↦
    if ht : t ∈ Ω k then some ⟨ω k t, Set.mem_iUnion.mpr ⟨k, t, ht, rfl⟩⟩ else none⟩, ?_⟩
  ext x; dsimp only [eval]; rw [stringAvgOp_apply]
  exact ((Finset.sum_congr rfl fun t ht ↦ by simp [ht]).trans
    (Finset.sum_subset (Finset.subset_univ (Ω k)) fun t _ ht ↦ by simp [ht])).symm

/-- Concrete GDSA specialization: if $\{q_k\}_{k=0}^\infty$ is bounded above, the weights
$\{\omega_k(t)\}_{t \in \Omega_k}$ attain finitely many values, and every operator in
`opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k))` recurs within bounded windows, then some
shifted tail `fun k ↦ stringAvgOp U (Ω (k₀ + k)) (ω (k₀ + k))` is $\limsup$-admissible. -/
theorem exists_shift_isLimsupAdmissible_stringAvgOp {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {m : ℕ} (U : Fin m → H → H) {q : ℕ → ℕ} (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) (hq_bdd : BddAbove (Set.range q))
    (hω_fin : (⋃ k : ℕ, (ω k) '' (Ω k : Set (Fin (q k) → Fin m))).Finite)
    (hwin : ∀ S ∈ opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
      ∃ M > 0, ∀ k : ℕ, ∃ n ∈ Finset.Ico k (k + M), stringAvgOp U (Ω n) (ω n) = S) :
    ∃ k₀ : ℕ, IsLimsupAdmissible (fun k ↦ stringAvgOp U (Ω (k₀ + k)) (ω (k₀ + k))) :=
  exists_shift_isLimsupAdmissible_of_finite_range
    (finite_range_stringAvgOp U Ω ω hq_bdd hω_fin) hwin

end LimsupAdmissible

/-! ### Quantitative Dissipation Inequalities and Nonexpansiveness -/

section QuantitativeDissipation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Sharp quantitative dissipation inequality for a string operator `stringOp U t` formed from
$\alpha_i$-relaxed firmly nonexpansive operators with $\alpha_i > 0$. -/
theorem norm_stringOp_sub_sq_add_mul_le {m r : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H}
    (hm : 0 < m) (hα : ∀ i, 0 < α i) (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (t : Fin r → Fin m) (x y : H) :
    let hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
    let c : ℝ := Finset.univ.inf' hne (fun i ↦ (2 - α i) * (α i)⁻¹)
    ‖stringOp U t x - stringOp U t y‖ ^ 2 +
        (r : ℝ)⁻¹ * c * ‖(x - stringOp U t x) - (y - stringOp U t y)‖ ^ 2 ≤
      ‖x - y‖ ^ 2 := by
  intro hne c
  have hc_nonneg : 0 ≤ c := Finset.le_inf' hne _ fun i _ ↦
    mul_nonneg (sub_nonneg.mpr (hU i).1.2) (inv_nonneg.mpr (hα i).le)
  have hc_step : ∀ (i : Fin m) (a b : H),
      ‖U i a - U i b‖ ^ 2 + c * ‖(a - U i a) - (b - U i b)‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by
    intro i a b
    have hci : c ≤ (2 - α i) * (α i)⁻¹ := Finset.inf'_le _ (Finset.mem_univ i)
    have hle := (hU i).norm_sub_sq_add_mul_le (hα i) a b
    nlinarith [sq_nonneg ‖(a - U i a) - (b - U i b)‖]
  induction r with
  | zero => simp [stringOp_zero]
  | succ d ih =>
    rcases eq_or_ne d 0 with rfl | hd
    · simp only [Nat.zero_add, Nat.cast_one, inv_one, one_mul, stringOp_succ, stringOp_zero]
      exact hc_step (t (Fin.last 0)) x y
    · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      let V₀ : H → H := stringOp U (t ∘ Fin.castSucc)
      let i : Fin m := t (Fin.last d)
      let u : H := (x - V₀ x) - (y - V₀ y)
      let w : H := (V₀ x - U i (V₀ x)) - (V₀ y - U i (V₀ y))
      have h0 : ‖V₀ x - V₀ y‖ ^ 2 + (d : ℝ)⁻¹ * c * ‖u‖ ^ 2 ≤ ‖x - y‖ ^ 2 := ih (t ∘ Fin.castSucc)
      have h1 : ‖U i (V₀ x) - U i (V₀ y)‖ ^ 2 + c * ‖w‖ ^ 2 ≤ ‖V₀ x - V₀ y‖ ^ 2 :=
        hc_step i (V₀ x) (V₀ y)
      have huw : (x - stringOp U t x) - (y - stringOp U t y) = u + w := by
        simp only [u, w, V₀, i, stringOp_succ]; abel
      have hquad : ((d : ℝ) + 1)⁻¹ * ‖u + w‖ ^ 2 ≤ (d : ℝ)⁻¹ * ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
        have hsq : ‖u + w‖ ^ 2 ≤ (‖u‖ + ‖w‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u w) 2
        have hstep1 : (d : ℝ) * ‖u + w‖ ^ 2 ≤ ((d : ℝ) + 1) * (‖u‖ ^ 2 + (d : ℝ) * ‖w‖ ^ 2) :=
          (mul_le_mul_of_nonneg_left hsq hd_pos.le).trans (by
            nlinarith [sq_nonneg (‖u‖ - (d : ℝ) * ‖w‖)])
        have hmul : ((d : ℝ) + 1)⁻¹ * ‖u + w‖ ^ 2 ≤ (d : ℝ)⁻¹ * (‖u‖ ^ 2 + (d : ℝ) * ‖w‖ ^ 2) := by
          rw [inv_mul_le_iff₀ hd1_pos, ← mul_le_mul_iff_right₀ hd_pos]
          have hcalc : ((d : ℝ) + 1) * ((d : ℝ)⁻¹ * (‖u‖ ^ 2 + (d : ℝ) * ‖w‖ ^ 2)) * (d : ℝ) =
              ((d : ℝ) + 1) * (‖u‖ ^ 2 + (d : ℝ) * ‖w‖ ^ 2) := by field_simp [hd_pos.ne']
          linarith [hstep1, hcalc]
        exact hmul.trans_eq (by field_simp [hd_pos.ne'])
      have hcmul := mul_le_mul_of_nonneg_left hquad hc_nonneg
      rw [Nat.cast_add, Nat.cast_one, huw]
      change ‖U i (V₀ x) - U i (V₀ y)‖ ^ 2 + ((d : ℝ) + 1)⁻¹ * c * ‖u + w‖ ^ 2 ≤ ‖x - y‖ ^ 2
      linarith

/-- Sharp quantitative dissipation inequality for a string-averaging operator
`stringAvgOp U (Ω k) (ω k)` with parameter `gdsaRho α q`. -/
theorem norm_stringAvgOp_sub_sq_add_rho_le {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H}
    {q : ℕ → ℕ} {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hm : 0 < m) (hα : ∀ i, 0 < α i) (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hq_pos : ∀ k, 0 < q k) (hq_bdd : BddAbove (Set.range q))
    (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (k : ℕ) (x y : H) :
    let T := stringAvgOp U (Ω k) (ω k)
    ‖T x - T y‖ ^ 2 + gdsaRho α q * ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  intro T
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
  let c : ℝ := Finset.univ.inf' hne (fun i ↦ (2 - α i) * (α i)⁻¹)
  have hc_nonneg : 0 ≤ c := Finset.le_inf' hne _ fun i _ ↦
    mul_nonneg (sub_nonneg.mpr (hU i).1.2) (inv_nonneg.mpr (hα i).le)
  have hρ_le : gdsaRho α q ≤ (q k : ℝ)⁻¹ * c := by
    rw [gdsaRho_eq hm α q]
    exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right
      (inv_anti₀ (Nat.cast_pos.mpr (hq_pos k)) (Nat.cast_le.mpr (le_gdsaMaxLen hq_bdd k)))
      hc_nonneg)
  have hρ_nonneg : 0 ≤ gdsaRho α q := gdsaRho_nonneg (fun i ↦ ⟨hα i, (hU i).1.2⟩) q
  have hterm : ∀ t ∈ Ω k, ‖stringOp U t x - stringOp U t y‖ ^ 2 +
      gdsaRho α q * ‖(x - stringOp U t x) - (y - stringOp U t y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := fun t _ ↦ by
    have hst := norm_stringOp_sub_sq_add_mul_le hm hα hU t x y; dsimp only at hst
    linarith [mul_le_mul_of_nonneg_right hρ_le
      (sq_nonneg ‖(x - stringOp U t x) - (y - stringOp U t y)‖)]
  have hjensen : ∀ (f : (Fin (q k) → Fin m) → H),
      ‖∑ t ∈ Ω k, ω k t • f t‖ ^ 2 ≤ ∑ t ∈ Ω k, ω k t * ‖f t‖ ^ 2 := fun f ↦ by
    have htri : ‖∑ t ∈ Ω k, ω k t • f t‖ ≤ ∑ t ∈ Ω k, ω k t * ‖f t‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hω_pos k t ht).le])
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Ω k)
      (fun t ↦ Real.sqrt (ω k t)) (fun t ↦ Real.sqrt (ω k t) * ‖f t‖)
    have h1 : (∑ t ∈ Ω k, Real.sqrt (ω k t) * (Real.sqrt (ω k t) * ‖f t‖)) =
        ∑ t ∈ Ω k, ω k t * ‖f t‖ := Finset.sum_congr rfl fun t ht ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt (hω_pos k t ht).le]
    have h2 : ∑ t ∈ Ω k, Real.sqrt (ω k t) ^ 2 = 1 := by
      rw [← hω_sum k]; exact Finset.sum_congr rfl fun t ht ↦ Real.sq_sqrt (hω_pos k t ht).le
    have h3 : ∑ t ∈ Ω k, (Real.sqrt (ω k t) * ‖f t‖) ^ 2 = ∑ t ∈ Ω k, ω k t * ‖f t‖ ^ 2 :=
      Finset.sum_congr rfl fun t ht ↦ by rw [mul_pow, Real.sq_sqrt (hω_pos k t ht).le]
    rw [h1, h2, h3, one_mul] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  have hT_diff : T x - T y = ∑ t ∈ Ω k, ω k t • (stringOp U t x - stringOp U t y) := by
    simp only [T, stringAvgOp_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ (smul_sub _ _ _).symm
  have hres_diff : (x - T x) - (y - T y) =
      ∑ t ∈ Ω k, ω k t • ((x - stringOp U t x) - (y - stringOp U t y)) := by
    have hside : ∀ z : H, z - T z = ∑ t ∈ Ω k, ω k t • (z - stringOp U t z) := fun z ↦ by
      calc z - T z = (∑ t ∈ Ω k, ω k t) • z - ∑ t ∈ Ω k, ω k t • stringOp U t z := by
            rw [hω_sum k, one_smul]; rfl
        _ = ∑ t ∈ Ω k, ω k t • (z - stringOp U t z) := by
            rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun t _ ↦ (smul_sub _ _ _).symm
    rw [hside x, hside y, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ (smul_sub _ _ _).symm
  have hJ1 := hjensen (fun t ↦ stringOp U t x - stringOp U t y)
  have hJ2 := hjensen (fun t ↦ (x - stringOp U t x) - (y - stringOp U t y))
  rw [← hT_diff] at hJ1; rw [← hres_diff] at hJ2
  calc ‖T x - T y‖ ^ 2 + gdsaRho α q * ‖(x - T x) - (y - T y)‖ ^ 2
      ≤ ∑ t ∈ Ω k, ω k t * ‖stringOp U t x - stringOp U t y‖ ^ 2 +
          gdsaRho α q * ∑ t ∈ Ω k, ω k t * ‖(x - stringOp U t x) - (y - stringOp U t y)‖ ^ 2 :=
        add_le_add hJ1 (mul_le_mul_of_nonneg_left hJ2 hρ_nonneg)
    _ = ∑ t ∈ Ω k, ω k t * (‖stringOp U t x - stringOp U t y‖ ^ 2 +
          gdsaRho α q * ‖(x - stringOp U t x) - (y - stringOp U t y)‖ ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
    _ ≤ ∑ t ∈ Ω k, ω k t * ‖x - y‖ ^ 2 :=
        Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (hterm t ht) (hω_pos k t ht).le
    _ = ‖x - y‖ ^ 2 := by rw [← Finset.sum_mul, hω_sum k, one_mul]

/-- Every string-averaging operator `stringAvgOp U (Ω k) (ω k)` formed from relaxed firmly
nonexpansive operators is nonexpansive. -/
theorem isNonexpansive_stringAvgOp {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H}
    {q : ℕ → ℕ} {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hm : 0 < m) (hα : ∀ i, 0 < α i) (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hq_pos : ∀ k, 0 < q k) (hq_bdd : BddAbove (Set.range q))
    (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1) (k : ℕ) :
    IsNonexpansive (stringAvgOp U (Ω k) (ω k)) := fun x y ↦ by
  have hdiss := norm_stringAvgOp_sub_sq_add_rho_le hm hα hU hq_pos hq_bdd hω_pos hω_sum k x y
  dsimp only at hdiss
  have hρ_nonneg : 0 ≤ gdsaRho α q := gdsaRho_nonneg (fun i ↦ ⟨hα i, (hU i).1.2⟩) q
  have hsq : ‖stringAvgOp U (Ω k) (ω k) x - stringAvgOp U (Ω k) (ω k) y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    nlinarith [sq_nonneg ‖(x - stringAvgOp U (Ω k) (ω k) x) - (y - stringAvgOp U (Ω k) (ω k) y)‖]
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

/-- Relaxation dissipation inequality: for any `0 ≤ lam`, the $\lambda$-relaxation of
$T_k = \mathrm{stringAvgOp}\,U\,(\Omega_k)\,(\omega_k)$ satisfies
$\|T_{k,\lambda}(x) - T_{k,\lambda}(y)\|^2 + \lambda(1 + \rho - \lambda)
\|(x - T_k(x)) - (y - T_k(y))\|^2 \le \|x - y\|^2$. -/
theorem norm_krasnoselskiiAvg_stringAvgOp_sub_sq_add_le {m : ℕ} {α : Fin m → ℝ}
    {U : Fin m → H → H} {q : ℕ → ℕ} {Ω : ∀ k, Finset (Fin (q k) → Fin m)}
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hq_pos : ∀ k, 0 < q k) (hq_bdd : BddAbove (Set.range q))
    (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    {k : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (x y : H) :
    let T := stringAvgOp U (Ω k) (ω k)
    let S := krasnoselskiiAvg lam T
    ‖S x - S y‖ ^ 2 + lam * (1 + gdsaRho α q - lam) * ‖(x - T x) - (y - T y)‖ ^ 2 ≤
      ‖x - y‖ ^ 2 := by
  intro T S
  let d : H := x - y
  let u : H := (x - T x) - (y - T y)
  have hT_diff : T x - T y = d - u := by simp only [d, u]; abel
  have hS_diff : S x - S y = d - lam • u := by simp only [S, krasnoselskiiAvg_apply, d, u]; module
  have hdiss := norm_stringAvgOp_sub_sq_add_rho_le hm hα hU hq_pos hq_bdd hω_pos hω_sum k x y
  dsimp only at hdiss
  change ‖T x - T y‖ ^ 2 + gdsaRho α q * ‖u‖ ^ 2 ≤ ‖d‖ ^ 2 at hdiss
  rw [hT_diff, norm_sub_sq_real d u] at hdiss
  have hmul := mul_le_mul_of_nonneg_left (show (1 + gdsaRho α q) * ‖u‖ ^ 2 ≤ 2 * ⟪d, u⟫_ℝ by
    linarith) hlam
  rw [hS_diff, norm_sub_sq_real d (lam • u), real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg hlam, mul_pow]
  linarith

/-- For $\lambda_k \in [\varepsilon, 1 + \rho_{\{U_i\}_{i=1}^m} - \varepsilon]$ with
$\varepsilon > 0$, the relaxed GDSA output operator
`krasnoselskiiAvg (lam k) (stringAvgOp U (Ω k) (ω k))` is nonexpansive for every $k$. -/
theorem isNonexpansive_relax_stringAvgOp {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H}
    {q : ℕ → ℕ} {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    {lam : ℕ → ℝ} {ε : ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hq_pos : ∀ k, 0 < q k) (hq_bdd : BddAbove (Set.range q))
    (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε)) :
    ∀ k : ℕ, IsNonexpansive (krasnoselskiiAvg (lam k) (stringAvgOp U (Ω k) (ω k))) := by
  intro k x y
  have hlam_nonneg : 0 ≤ lam k := hε.le.trans (hlam k).1
  have hdiss := norm_krasnoselskiiAvg_stringAvgOp_sub_sq_add_le
    hm hα hU hq_pos hq_bdd hω_pos hω_sum (k := k) hlam_nonneg x y
  dsimp only at hdiss
  have hwt : 0 ≤ lam k * (1 + gdsaRho α q - lam k) :=
    mul_nonneg hlam_nonneg (by linarith [(hlam k).2])
  have hsq : ‖krasnoselskiiAvg (lam k) (stringAvgOp U (Ω k) (ω k)) x -
      krasnoselskiiAvg (lam k) (stringAvgOp U (Ω k) (ω k)) y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    nlinarith [sq_nonneg ‖(x - stringAvgOp U (Ω k) (ω k) x) - (y - stringAvgOp U (Ω k) (ω k) y)‖]
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

end QuantitativeDissipation

/-! ### Unperturbed and Superiorized GDSA Algorithms -/

section Algorithms

/-- The GDSA algorithmic step operator $S_k = (T_{(\Omega_k, \omega_k)})_{\lambda_k}$ at
iteration $k$. -/
def gdsaStepOp {H : Type*} [AddCommGroup H] [Module ℝ H] {m : ℕ}
    (U : Fin m → H → H) (q : ℕ → ℕ)
    (Ω : ∀ k, Finset (Fin (q k) → Fin m)) (ω : ∀ k, (Fin (q k) → Fin m) → ℝ)
    (lam : ℕ → ℝ) (k : ℕ) : H → H :=
  krasnoselskiiAvg (lam k) (stringAvgOp U (Ω k) (ω k))
/-- Definitional equality for `gdsaStepOp`. -/
theorem gdsaStepOp_def {H : Type*} [AddCommGroup H] [Module ℝ H] {m : ℕ}
    (U : Fin m → H → H) (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) (lam : ℕ → ℝ) (k : ℕ) :
    gdsaStepOp U q Ω ω lam k = krasnoselskiiAvg (lam k) (stringAvgOp U (Ω k) (ω k)) := rfl
/-- Pointwise evaluation formula for `gdsaStepOp`. -/
@[simp, grind =] theorem gdsaStepOp_apply {H : Type*} [AddCommGroup H] [Module ℝ H] {m : ℕ}
    (U : Fin m → H → H) (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) (lam : ℕ → ℝ) (k : ℕ) (x : H) :
    gdsaStepOp U q Ω ω lam k x = krasnoselskiiAvg (lam k) (stringAvgOp U (Ω k) (ω k)) x := rfl
/-- Every `gdsaStepOp` with $\lambda_k \in [\varepsilon, 1 + \rho_{\{U_i\}_{i=1}^m} - \varepsilon]$
($\varepsilon > 0$) is nonexpansive. -/
theorem isNonexpansive_gdsaStepOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    {lam : ℕ → ℝ} {ε : ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i)) (hq_pos : ∀ k, 0 < q k)
    (hq_bdd : BddAbove (Set.range q)) (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t)
    (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1) (hε : 0 < ε)
    (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε)) :
    ∀ k : ℕ, IsNonexpansive (gdsaStepOp U q Ω ω lam k) :=
  isNonexpansive_relax_stringAvgOp hm hα hU hq_pos hq_bdd hω_pos hω_sum hε hlam
/-- The unperturbed GDSA iterative sequence
$x^{k+1} = x^k + \lambda_k (T_{(\Omega_k, \omega_k)}(x^k) - x^k)$ starting at $x_0$. -/
def gdsaSeq {H : Type*} [AddCommGroup H] [Module ℝ H] {m : ℕ}
    (U : Fin m → H → H) (q : ℕ → ℕ)
    (Ω : ∀ k, Finset (Fin (q k) → Fin m)) (ω : ∀ k, (Fin (q k) → Fin m) → ℝ)
    (lam : ℕ → ℝ) (x₀ : H) : ℕ → H :=
  algoIter (gdsaStepOp U q Ω ω lam) x₀
/-- Definitional equality for `gdsaSeq`. -/
theorem gdsaSeq_def {H : Type*} [AddCommGroup H] [Module ℝ H] {m : ℕ}
    (U : Fin m → H → H) (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) (lam : ℕ → ℝ) (x₀ : H) :
    gdsaSeq U q Ω ω lam x₀ = algoIter (gdsaStepOp U q Ω ω lam) x₀ := rfl
/-- Initial value of `gdsaSeq` at index `0`. -/
@[simp] theorem gdsaSeq_zero {H : Type*} [AddCommGroup H] [Module ℝ H] {m : ℕ}
    (U : Fin m → H → H) (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) (lam : ℕ → ℝ) (x₀ : H) :
    gdsaSeq U q Ω ω lam x₀ 0 = x₀ := rfl
/-- Recursive update formula for `gdsaSeq` in terms of `krasnoselskiiAvg`. -/
theorem gdsaSeq_succ_krasnoselskiiAvg {H : Type*} [AddCommGroup H] [Module ℝ H] {m : ℕ}
    (U : Fin m → H → H) (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) (lam : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    gdsaSeq U q Ω ω lam x₀ (k + 1) =
      krasnoselskiiAvg (lam k) (stringAvgOp U (Ω k) (ω k)) (gdsaSeq U q Ω ω lam x₀ k) := rfl
/-- Recursive update formula for `gdsaSeq`:
$x^{k+1} = x^k + \lambda_k (T_{(\Omega_k, \omega_k)}(x^k) - x^k)$. -/
theorem gdsaSeq_succ {H : Type*} [AddCommGroup H] [Module ℝ H] {m : ℕ}
    (U : Fin m → H → H) (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) (lam : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    gdsaSeq U q Ω ω lam x₀ (k + 1) =
      gdsaSeq U q Ω ω lam x₀ k +
        lam k • (stringAvgOp U (Ω k) (ω k) (gdsaSeq U q Ω ω lam x₀ k) -
          gdsaSeq U q Ω ω lam x₀ k) := by
  rw [gdsaSeq_succ_krasnoselskiiAvg, krasnoselskiiAvg_apply]; module

section SuperiorizedGDSA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Normalized negative subgradient step direction for the superiorized GDSA algorithm:
$0$ if $0 \in \partial\phi(z)$, and $-\|s\|^{-1} s$ otherwise. -/
noncomputable def supGDSADir (φ : H → ℝ) (z s : H) : H := by
  classical exact if (0 : H) ∈ subdiff φ z then 0 else -‖s‖⁻¹ • s
/-- Definitional equality for `supGDSADir`. -/
theorem supGDSADir_def (φ : H → ℝ) (z s : H) :
    supGDSADir φ z s = by
      classical exact if (0 : H) ∈ subdiff φ z then 0 else -‖s‖⁻¹ • s := rfl
/-- When $0 \in \partial\phi(z)$, `supGDSADir φ z s = 0`. -/
theorem supGDSADir_of_zero_mem {φ : H → ℝ} {z : H} (h : (0 : H) ∈ subdiff φ z) (s : H) :
    supGDSADir φ z s = 0 := by
  classical change (if (0 : H) ∈ subdiff φ z then 0 else -‖s‖⁻¹ • s) = 0; split_ifs; rfl
/-- When $0 \notin \partial\phi(z)$, `supGDSADir φ z s = -‖s‖⁻¹ • s`. -/
theorem supGDSADir_of_zero_notMem {φ : H → ℝ} {z : H} (h : (0 : H) ∉ subdiff φ z) (s : H) :
    supGDSADir φ z s = -‖s‖⁻¹ • s := by
  classical change (if (0 : H) ∈ subdiff φ z then 0 else -‖s‖⁻¹ • s) = -‖s‖⁻¹ • s; split_ifs; rfl
/-- When $0 \notin \partial\phi(z)$ and $s \in \partial\phi(z)$, `supGDSADir φ z s` has unit
norm. -/
theorem norm_supGDSADir_eq_one {φ : H → ℝ} {z s : H} (h0 : (0 : H) ∉ subdiff φ z)
    (hs : s ∈ subdiff φ z) : ‖supGDSADir φ z s‖ = 1 := by
  rw [supGDSADir_of_zero_notMem h0, norm_smul, norm_neg, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr fun h ↦ h0 (h ▸ hs))
/-- Every subgradient step direction `supGDSADir φ z s` for $s \in \partial\phi(z)$ has norm at
most $1$. -/
theorem norm_supGDSADir_le_one {φ : H → ℝ} {z s : H} (hs : s ∈ subdiff φ z) :
    ‖supGDSADir φ z s‖ ≤ 1 := by
  by_cases h0 : (0 : H) ∈ subdiff φ z
  · rw [supGDSADir_of_zero_mem h0, norm_zero]; exact zero_le_one
  · exact (norm_supGDSADir_eq_one h0 hs).le
/-- Predicate stating that `sel k n z` is a subgradient of $\phi$ at $z$ for all outer
indices $k$, inner indices $n$, and points $z \in H$. -/
def IsSubgradSelection (φ : H → ℝ) {N : ℕ → ℕ} (sel : ∀ k, Fin (N k) → H → H) : Prop :=
  ∀ k (n : Fin (N k)) (z : H), sel k n z ∈ subdiff φ z
/-- Definitional equality for `IsSubgradSelection`. -/
theorem isSubgradSelection_def (φ : H → ℝ) {N : ℕ → ℕ} (sel : ∀ k, Fin (N k) → H → H) :
    IsSubgradSelection φ sel = (∀ k (n : Fin (N k)) (z : H), sel k n z ∈ subdiff φ z) := rfl
/-- Characterization of `IsSubgradSelection`. -/
@[simp, grind =] theorem isSubgradSelection_iff {φ : H → ℝ} {N : ℕ → ℕ}
    {sel : ∀ k, Fin (N k) → H → H} :
    IsSubgradSelection φ sel ↔ ∀ k (n : Fin (N k)) (z : H), sel k n z ∈ subdiff φ z := Iff.rfl
/-- A canonical subgradient selection of $\partial\phi$, choosing an element of `subdiff φ z`
whenever nonempty. -/
noncomputable def canonicalSubgradSelection (φ : H → ℝ) (N : ℕ → ℕ) :
    ∀ k, Fin (N k) → H → H := fun _ _ z ↦ by
  classical exact if h : (subdiff φ z).Nonempty then h.some else 0
/-- On a real Hilbert space, `canonicalSubgradSelection φ N` is a valid subgradient selection for
any globally convex continuous function $\phi : H \to \mathbb{R}$. -/
theorem isSubgradSelection_canonicalSubgradSelection [CompleteSpace H] {φ : H → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hcont : Continuous φ) (N : ℕ → ℕ) :
    IsSubgradSelection φ (canonicalSubgradSelection φ N) := by
  intro _ _ z; classical
  have hne : (subdiff φ z).Nonempty := subdiff_nonempty hconv hcont.continuousAt
  change (if h : (subdiff φ z).Nonempty then h.some else 0) ∈ subdiff φ z
  rw [dite_eq_left hne]; exact hne.some_mem
/-- Inner perturbation loop for superiorized GDSA starting from $y \in H$ with step sizes
$\beta : \mathrm{Fin}\,p \to \mathbb{R}$ and subgradient selectors
$\mathrm{sel} : \mathrm{Fin}\,p \to H \to H$. -/
noncomputable def supGDSAInner (φ : H → ℝ) {p : ℕ} (βk : Fin p → ℝ)
    (selk : Fin p → H → H) (y : H) : H :=
  match p with
  | 0 => y
  | d + 1 =>
    let z := supGDSAInner φ (βk ∘ Fin.castSucc) (selk ∘ Fin.castSucc) y
    z + βk (Fin.last d) • supGDSADir φ z (selk (Fin.last d) z)
/-- Base case of `supGDSAInner` for $p = 0$ inner steps. -/
theorem supGDSAInner_zero (φ : H → ℝ) (βk : Fin 0 → ℝ) (selk : Fin 0 → H → H) (y : H) :
    supGDSAInner φ βk selk y = y := rfl
/-- Recursive step of `supGDSAInner` for $d + 1$ inner steps. -/
theorem supGDSAInner_succ (φ : H → ℝ) {d : ℕ} (βk : Fin (d + 1) → ℝ)
    (selk : Fin (d + 1) → H → H) (y : H) :
    supGDSAInner φ βk selk y =
      let z := supGDSAInner φ (βk ∘ Fin.castSucc) (selk ∘ Fin.castSucc) y
      z + βk (Fin.last d) • supGDSADir φ z (selk (Fin.last d) z) := rfl
/-- The $n$-th normalized perturbation direction vector $v^{k, n}$ generated by the inner loop
of superiorized GDSA starting from $y \in H$. -/
noncomputable def supGDSAVec (φ : H → ℝ) {p : ℕ} (βk : Fin p → ℝ)
    (selk : Fin p → H → H) (y : H) (n : Fin p) : H :=
  let z := supGDSAInner φ (βk ∘ Fin.castLE n.isLt.le) (selk ∘ Fin.castLE n.isLt.le) y
  supGDSADir φ z (selk n z)
/-- Pointwise evaluation formula for `supGDSAVec`. -/
theorem supGDSAVec_apply (φ : H → ℝ) {p : ℕ} (βk : Fin p → ℝ)
    (selk : Fin p → H → H) (y : H) (n : Fin p) :
    supGDSAVec φ βk selk y n =
      let z := supGDSAInner φ (βk ∘ Fin.castLE n.isLt.le) (selk ∘ Fin.castLE n.isLt.le) y
      supGDSADir φ z (selk n z) := rfl
private lemma supGDSAVec_castLE (φ : H → ℝ) {m p : ℕ} (hmp : m ≤ p) (βk : Fin p → ℝ)
    (selk : Fin p → H → H) (y : H) (j : Fin m) :
    supGDSAVec φ (βk ∘ Fin.castLE hmp) (selk ∘ Fin.castLE hmp) y j =
      supGDSAVec φ βk selk y (Fin.castLE hmp j) := by
  have hfn : (βk ∘ Fin.castLE hmp) ∘ Fin.castLE j.isLt.le =
      βk ∘ Fin.castLE (Fin.castLE hmp j).isLt.le := funext fun _ ↦ rfl
  have hsn : (selk ∘ Fin.castLE hmp) ∘ Fin.castLE j.isLt.le =
      selk ∘ Fin.castLE (Fin.castLE hmp j).isLt.le := funext fun _ ↦ rfl
  change supGDSADir φ (supGDSAInner φ ((βk ∘ Fin.castLE hmp) ∘ Fin.castLE j.isLt.le)
      ((selk ∘ Fin.castLE hmp) ∘ Fin.castLE j.isLt.le) y) _ = _
  rw [hfn, hsn]; rfl
private lemma supGDSAVec_last (φ : H → ℝ) {d : ℕ} (βk : Fin (d + 1) → ℝ)
    (selk : Fin (d + 1) → H → H) (y : H) :
    supGDSAVec φ βk selk y (Fin.last d) =
      let z := supGDSAInner φ (βk ∘ Fin.castSucc) (selk ∘ Fin.castSucc) y
      supGDSADir φ z (selk (Fin.last d) z) := by
  have hcast : Fin.castLE (Fin.last d).isLt.le = (Fin.castSucc : Fin d → Fin (d + 1)) :=
    funext fun _ ↦ Fin.ext rfl
  simp only [supGDSAVec_apply, hcast]
/-- Exact sum decomposition of the inner superiorized GDSA iterate:
`supGDSAInner φ βk selk y = y + ∑ n, βk n • supGDSAVec φ βk selk y n`. -/
theorem supGDSAInner_eq_add_sum (φ : H → ℝ) {p : ℕ} (βk : Fin p → ℝ)
    (selk : Fin p → H → H) (y : H) :
    supGDSAInner φ βk selk y = y + ∑ n : Fin p, βk n • supGDSAVec φ βk selk y n := by
  induction p with
  | zero => simp [supGDSAInner_zero]
  | succ d ih =>
    rw [supGDSAInner_succ]; dsimp only
    rw [← supGDSAVec_last, ih (βk ∘ Fin.castSucc) (selk ∘ Fin.castSucc)]
    rw [add_assoc, Fin.sum_univ_castSucc]; congr 1
/-- Recursive subgradient characterization of `supGDSAVec`: each $v^{k, n}$ is evaluated at
$y + \sum_{i < n} \beta_{k, i} v^{k, i}$. -/
theorem supGDSAVec_eq_supGDSADir (φ : H → ℝ) {p : ℕ} (βk : Fin p → ℝ)
    (selk : Fin p → H → H) (y : H) (n : Fin p) :
    let z := y + ∑ i ∈ Finset.Iio n, βk i • supGDSAVec φ βk selk y i
    supGDSAVec φ βk selk y n = supGDSADir φ z (selk n z) := by
  intro z
  have hz : supGDSAInner φ (βk ∘ Fin.castLE n.isLt.le) (selk ∘ Fin.castLE n.isLt.le) y = z := by
    rw [supGDSAInner_eq_add_sum]; dsimp only [z]; congr 1
    refine Finset.sum_bij (fun (i : Fin n.val) _ ↦ Fin.castLE n.isLt.le i)
      (fun i _ ↦ Finset.mem_Iio.mpr i.isLt) (fun _ _ _ _ hi ↦ Fin.ext (Fin.mk.inj hi))
      (fun j hj ↦ ⟨⟨j.val, Fin.lt_def.mp (Finset.mem_Iio.mp hj)⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun i _ ↦ by dsimp only [Function.comp_apply]; rw [supGDSAVec_castLE]
  rw [supGDSAVec_apply]; dsimp only; rw [hz]
/-- The superiorized GDSA iterative sequence generated by alternating an inner subgradient
perturbation loop with the relaxed string-averaging step `gdsaStepOp`. -/
noncomputable def supGDSASeq {m : ℕ} (U : Fin m → H → H) (q : ℕ → ℕ)
    (Ω : ∀ k, Finset (Fin (q k) → Fin m)) (ω : ∀ k, (Fin (q k) → Fin m) → ℝ)
    (lam : ℕ → ℝ) (φ : H → ℝ) (N : ℕ → ℕ) (β : ∀ k, Fin (N k) → ℝ)
    (sel : ∀ k, Fin (N k) → H → H) (y₀ : H) : ℕ → H
  | 0 => y₀
  | k + 1 => gdsaStepOp U q Ω ω lam k
      (supGDSAInner φ (β k) (sel k) (supGDSASeq U q Ω ω lam φ N β sel y₀ k))
/-- Definitional equality for `supGDSASeq`. -/
theorem supGDSASeq_def {m : ℕ} (U : Fin m → H → H) (q : ℕ → ℕ)
    (Ω : ∀ k, Finset (Fin (q k) → Fin m)) (ω : ∀ k, (Fin (q k) → Fin m) → ℝ)
    (lam : ℕ → ℝ) (φ : H → ℝ) (N : ℕ → ℕ) (β : ∀ k, Fin (N k) → ℝ)
    (sel : ∀ k, Fin (N k) → H → H) (y₀ : H) : ∀ k : ℕ, supGDSASeq U q Ω ω lam φ N β sel y₀ k =
      match k with
      | 0 => y₀
      | n + 1 => gdsaStepOp U q Ω ω lam n
          (supGDSAInner φ (β n) (sel n) (supGDSASeq U q Ω ω lam φ N β sel y₀ n))
  | 0 => rfl
  | _ + 1 => rfl
/-- Initial value of `supGDSASeq` at index `0`. -/
@[simp] theorem supGDSASeq_zero {m : ℕ} (U : Fin m → H → H) (q : ℕ → ℕ)
    (Ω : ∀ k, Finset (Fin (q k) → Fin m)) (ω : ∀ k, (Fin (q k) → Fin m) → ℝ)
    (lam : ℕ → ℝ) (φ : H → ℝ) (N : ℕ → ℕ) (β : ∀ k, Fin (N k) → ℝ)
    (sel : ∀ k, Fin (N k) → H → H) (y₀ : H) :
    supGDSASeq U q Ω ω lam φ N β sel y₀ 0 = y₀ := rfl
/-- Recursive update formula for `supGDSASeq` via `krasnoselskiiAvg` and the perturbation sum. -/
theorem supGDSASeq_succ_krasnoselskiiAvg {m : ℕ} (U : Fin m → H → H) (q : ℕ → ℕ)
    (Ω : ∀ k, Finset (Fin (q k) → Fin m)) (ω : ∀ k, (Fin (q k) → Fin m) → ℝ)
    (lam : ℕ → ℝ) (φ : H → ℝ) (N : ℕ → ℕ) (β : ∀ k, Fin (N k) → ℝ)
    (sel : ∀ k, Fin (N k) → H → H) (y₀ : H) (k : ℕ) :
    let yk := supGDSASeq U q Ω ω lam φ N β sel y₀ k
    let v := supGDSAVec φ (β k) (sel k) yk
    supGDSASeq U q Ω ω lam φ N β sel y₀ (k + 1) =
      krasnoselskiiAvg (lam k) (stringAvgOp U (Ω k) (ω k)) (yk + ∑ n : Fin (N k), β k n • v n) := by
  change gdsaStepOp U q Ω ω lam k (supGDSAInner φ (β k) (sel k) _) = _
  rw [gdsaStepOp_apply, supGDSAInner_eq_add_sum]
/-- Expanded recursive update formula for `supGDSASeq`:
$y^{k+1} = y^k + \sum_n \beta_{k,n} v^{k,n} + \lambda_k (T_{(\Omega_k, \omega_k)}
(y^k + \sum_n \beta_{k,n} v^{k,n}) - y^k - \sum_n \beta_{k,n} v^{k,n})$. -/
theorem supGDSASeq_succ {m : ℕ} (U : Fin m → H → H) (q : ℕ → ℕ)
    (Ω : ∀ k, Finset (Fin (q k) → Fin m)) (ω : ∀ k, (Fin (q k) → Fin m) → ℝ)
    (lam : ℕ → ℝ) (φ : H → ℝ) (N : ℕ → ℕ) (β : ∀ k, Fin (N k) → ℝ)
    (sel : ∀ k, Fin (N k) → H → H) (y₀ : H) (k : ℕ) :
    let yk := supGDSASeq U q Ω ω lam φ N β sel y₀ k
    let v := supGDSAVec φ (β k) (sel k) yk
    let p := ∑ n : Fin (N k), β k n • v n
    supGDSASeq U q Ω ω lam φ N β sel y₀ (k + 1) =
      yk + p + lam k • (stringAvgOp U (Ω k) (ω k) (yk + p) - yk - p) := by
  intro yk v p; rw [supGDSASeq_succ_krasnoselskiiAvg, krasnoselskiiAvg_apply]
  have hsub : stringAvgOp U (Ω k) (ω k) (yk + p) - yk - p =
      stringAvgOp U (Ω k) (ω k) (yk + p) - (yk + p) := by abel
  rw [hsub]; module
/-- Under `0 < N k`, `0 < β k n`, summability of `∑ n, β k n`, and `IsSubgradSelection φ sel`,
the aggregated step sizes `β_tot k = ∑ n, β k n` and direction vectors
`v_tot k = (β_tot k)⁻¹ • ∑ n, β k n • v k n` form a valid `IsBoundedPerturbation`. -/
theorem isBoundedPerturbation_supGDSA {m : ℕ} (U : Fin m → H → H) (q : ℕ → ℕ)
    (Ω : ∀ k, Finset (Fin (q k) → Fin m)) (ω : ∀ k, (Fin (q k) → Fin m) → ℝ)
    (lam : ℕ → ℝ) {φ : H → ℝ} {N : ℕ → ℕ} {β : ∀ k, Fin (N k) → ℝ}
    {sel : ∀ k, Fin (N k) → H → H} (hN : ∀ k, 0 < N k) (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n)
    (hβ_sum : Summable (fun k ↦ ∑ n : Fin (N k), β k n))
    (hsel : IsSubgradSelection φ sel) (y₀ : H) :
    let y := supGDSASeq U q Ω ω lam φ N β sel y₀
    let β_tot : ℕ → ℝ := fun k ↦ ∑ n : Fin (N k), β k n
    let v_tot : ℕ → H :=
      fun k ↦ (β_tot k)⁻¹ • ∑ n : Fin (N k), β k n • supGDSAVec φ (β k) (sel k) (y k) n
    IsBoundedPerturbation β_tot v_tot := by
  intro y β_tot v_tot
  have hβ_tot_pos : ∀ k : ℕ, 0 < β_tot k := fun k ↦ Finset.sum_pos (fun n _ ↦ hβ_pos k n)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hN k)))
  refine ⟨hβ_tot_pos, hβ_sum, Metric.isBounded_iff_subset_closedBall (0 : H) |>.mpr ⟨1, ?_⟩⟩
  rintro _ ⟨k, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [v_tot]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hβ_tot_pos k).le)]
  have hsum_norm : ‖∑ n : Fin (N k), β k n • supGDSAVec φ (β k) (sel k) (y k) n‖ ≤ β_tot k := by
    calc ‖∑ n : Fin (N k), β k n • supGDSAVec φ (β k) (sel k) (y k) n‖
        ≤ ∑ n : Fin (N k), ‖β k n • supGDSAVec φ (β k) (sel k) (y k) n‖ := norm_sum_le _ _
      _ ≤ ∑ n : Fin (N k), β k n * 1 := Finset.sum_le_sum fun n _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hβ_pos k n).le, supGDSAVec_apply]
          exact mul_le_mul_of_nonneg_left (norm_supGDSADir_le_one (hsel k n _)) (hβ_pos k n).le
      _ = β_tot k := by simp [β_tot]
  exact (mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr (hβ_tot_pos k).le)).trans_eq
    (inv_mul_cancel₀ (hβ_tot_pos k).ne')
/-- Exact identification of `supGDSASeq` with `perturbedAlgoIter (gdsaStepOp U q Ω ω lam)`
for the aggregated perturbation parameters `β_tot` and `v_tot`. -/
theorem supGDSASeq_eq_perturbedAlgoIter {m : ℕ} (U : Fin m → H → H) (q : ℕ → ℕ)
    (Ω : ∀ k, Finset (Fin (q k) → Fin m)) (ω : ∀ k, (Fin (q k) → Fin m) → ℝ)
    (lam : ℕ → ℝ) (φ : H → ℝ) {N : ℕ → ℕ} (β : ∀ k, Fin (N k) → ℝ)
    (sel : ∀ k, Fin (N k) → H → H) (hN : ∀ k, 0 < N k)
    (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n) (y₀ : H) :
    let y := supGDSASeq U q Ω ω lam φ N β sel y₀
    let β_tot : ℕ → ℝ := fun k ↦ ∑ n : Fin (N k), β k n
    let v_tot : ℕ → H :=
      fun k ↦ (β_tot k)⁻¹ • ∑ n : Fin (N k), β k n • supGDSAVec φ (β k) (sel k) (y k) n
    y = perturbedAlgoIter (gdsaStepOp U q Ω ω lam) β_tot v_tot y₀ := by
  intro y β_tot v_tot
  funext k; induction k with
  | zero => rfl
  | succ k ih =>
    have hβ_tot_pos : 0 < β_tot k := Finset.sum_pos (fun n _ ↦ hβ_pos k n)
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hN k)))
    change supGDSASeq U q Ω ω lam φ N β sel y₀ (k + 1) =
      gdsaStepOp U q Ω ω lam k (perturbedAlgoIter (gdsaStepOp U q Ω ω lam) β_tot v_tot y₀ k +
        β_tot k • v_tot k)
    rw [← ih, smul_inv_smul₀ hβ_tot_pos.ne']
    change gdsaStepOp U q Ω ω lam k (supGDSAInner φ (β k) (sel k) (y k)) =
      gdsaStepOp U q Ω ω lam k (y k + ∑ n : Fin (N k), β k n • supGDSAVec φ (β k) (sel k) (y k) n)
    rw [supGDSAInner_eq_add_sum]

end SuperiorizedGDSA

end Algorithms

/-! ### Convergence, Perturbation Resilience, and Parameter Specializations -/

section ConvergenceAndResilience

private lemma gdsa_perturbed_converge_aux {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H}
    {q : ℕ → ℕ} {Ω : ∀ k, Finset (Fin (q k) → Fin m)}
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ} {lam : ℕ → ℝ} {ε : ℝ}
    (hm : 0 < m) (hα : ∀ i, 0 < α i) (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hq_pos : ∀ k, 0 < q k) (hq_bdd : BddAbove (Set.range q))
    (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hC : (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))).Nonempty)
    (hadm : IsLimsupAdmissible (fun k ↦ stringAvgOp U (Ω k) (ω k)))
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε))
    {err : ℕ → H} (herr_sum : Summable (fun k ↦ ‖err k‖))
    {y : ℕ → H} (hy_step : ∀ k, y (k + 1) = gdsaStepOp U q Ω ω lam k (y k + err k)) :
    (∃ xStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
      Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H xStar))) ∧
    ((∀ T ∈ opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)), IsApproxShrinking T) →
      IsBoundedlyRegular (opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)))
        Function.fixedPoints →
      ∃ xStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
        Tendsto y atTop (𝓝 xStar)) := by
  let T_seq : ℕ → H → H := fun k ↦ stringAvgOp U (Ω k) (ω k)
  let C : Set H := limsupFixedSet T_seq
  let I : Set (H → H) := opLimsupSet T_seq
  have hC_ne : C.Nonempty := hC
  have hC_eq : C = commonFixedSet T_seq := hadm.limsupFixedSet_eq_commonFixedSet
  have hT_nonexp : ∀ k, IsNonexpansive (T_seq k) :=
    isNonexpansive_stringAvgOp hm hα hU hq_pos hq_bdd hω_pos hω_sum
  have hS_nonexp : ∀ k, IsNonexpansive (gdsaStepOp U q Ω ω lam k) :=
    isNonexpansive_gdsaStepOp hm hα hU hq_pos hq_bdd hω_pos hω_sum hε hlam
  have hI_nonexp : ∀ T ∈ I, IsNonexpansive T := fun T hT ↦ by
    obtain ⟨k, -, rfl⟩ := mem_opLimsupSet_iff.mp hT 0; exact hT_nonexp k
  have hz_fix : ∀ z ∈ C, ∀ k : ℕ, T_seq k z = z ∧ gdsaStepOp U q Ω ω lam k z = z := fun z hz k ↦ by
    have hz_Tk : T_seq k z = z := (hC_eq ▸ mem_commonFixedSet_iff.mp) hz k
    refine ⟨hz_Tk, ?_⟩
    change (1 - lam k) • z + lam k • T_seq k z = z
    rw [hz_Tk, ← add_smul, sub_add_cancel, one_smul]
  have hstep_dist : ∀ z ∈ C, ∀ k : ℕ, ‖y (k + 1) - z‖ ≤ ‖y k - z‖ + ‖err k‖ := fun z hz k ↦ by
    calc ‖y (k + 1) - z‖
        = ‖gdsaStepOp U q Ω ω lam k (y k + err k) - gdsaStepOp U q Ω ω lam k z‖ := by
          rw [hy_step k, (hz_fix z hz k).2]
      _ ≤ ‖(y k - z) + err k‖ := by simpa [add_sub_right_comm] using hS_nonexp k (y k + err k) z
      _ ≤ ‖y k - z‖ + ‖err k‖ := norm_add_le _ _
  have hy_dist_le : ∀ z ∈ C, ∀ k m : ℕ, k ≤ m →
      ‖y m - z‖ ≤ ‖y k - z‖ + ∑ i ∈ Finset.Ico k m, ‖err i‖ := by
    intro z hz k m hkm
    induction m with
    | zero => obtain rfl : k = 0 := Nat.le_zero.mp hkm; simp
    | succ n ih =>
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · simp
      · have hkn : k ≤ n := Nat.lt_succ_iff.mp hlt
        rw [Finset.sum_Ico_succ_top hkn]; linarith [hstep_dist z hz n, ih hkn]
  let z₀ : H := hC_ne.choose
  have hz₀ : z₀ ∈ C := hC_ne.choose_spec
  let R₀ : ℝ := ‖y 0 - z₀‖ + ∑' i, ‖err i‖
  let E₀ : ℝ := ∑' i, ‖err i‖
  have hy_z₀_le : ∀ k : ℕ, ‖y k - z₀‖ ≤ R₀ := fun k ↦ by
    have h0 := hy_dist_le z₀ hz₀ 0 k (Nat.zero_le k)
    rw [Nat.Ico_zero_eq_range] at h0
    linarith [herr_sum.sum_le_tsum (Finset.range k) fun _ _ ↦ norm_nonneg _]
  have herr_le : ∀ k : ℕ, ‖err k‖ ≤ E₀ := fun k ↦ by
    simpa using herr_sum.sum_le_tsum {k} fun _ _ ↦ norm_nonneg _
  have hE₀_nonneg : 0 ≤ E₀ := tsum_nonneg fun _ ↦ norm_nonneg _
  have hR₀_nonneg : 0 ≤ R₀ := add_nonneg (norm_nonneg _) hE₀_nonneg
  have hρ_le : gdsaRho α q ≤ 1 := gdsaRho_le_one α q
  have hdiss_step : ∀ z ∈ C, ∀ k : ℕ,
      ‖y (k + 1) - z‖ ^ 2 ≤ ‖y k - z‖ ^ 2 -
        ε ^ 2 * ‖(y k + err k) - T_seq k (y k + err k)‖ ^ 2 +
          (2 * (R₀ + ‖z₀ - z‖) + E₀) * ‖err k‖ := by
    intro z hz k
    let u : H := y k + err k
    have hlam_nonneg : 0 ≤ lam k := hε.le.trans (hlam k).1
    have hlam_prod : ε ^ 2 ≤ lam k * (1 + gdsaRho α q - lam k) := by
      have h1 : ε ≤ lam k := (hlam k).1
      have h2 : ε ≤ 1 + gdsaRho α q - lam k := by linarith [(hlam k).2]
      nlinarith [hε.le]
    have hdiss := norm_krasnoselskiiAvg_stringAvgOp_sub_sq_add_le
      hm hα hU hq_pos hq_bdd hω_pos hω_sum (k := k) hlam_nonneg u z
    change ‖gdsaStepOp U q Ω ω lam k u - gdsaStepOp U q Ω ω lam k z‖ ^ 2 +
        lam k * (1 + gdsaRho α q - lam k) * ‖(u - T_seq k u) - (z - T_seq k z)‖ ^ 2 ≤
      ‖u - z‖ ^ 2 at hdiss
    rw [← hy_step k, (hz_fix z hz k).2, (hz_fix z hz k).1, sub_self, sub_zero] at hdiss
    have hmul : ε ^ 2 * ‖u - T_seq k u‖ ^ 2 ≤
        lam k * (1 + gdsaRho α q - lam k) * ‖u - T_seq k u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hlam_prod (sq_nonneg _)
    have hyz_le : ‖y k - z‖ ≤ R₀ + ‖z₀ - z‖ := by
      have hsub : y k - z = (y k - z₀) + (z₀ - z) := by abel
      rw [hsub]; exact (norm_add_le _ _).trans (add_le_add (hy_z₀_le k) le_rfl)
    have huz_le : ‖u - z‖ ≤ ‖y k - z‖ + ‖err k‖ := by
      have hsub : u - z = (y k - z) + err k := by dsimp [u]; abel
      rw [hsub]; exact norm_add_le _ _
    have huz_sq : ‖u - z‖ ^ 2 ≤ ‖y k - z‖ ^ 2 + (2 * (R₀ + ‖z₀ - z‖) + E₀) * ‖err k‖ := by
      have h1 := pow_le_pow_left₀ (norm_nonneg (u - z)) huz_le 2
      have h2 : (‖y k - z‖ + ‖err k‖) ^ 2 =
          ‖y k - z‖ ^ 2 + (2 * ‖y k - z‖ + ‖err k‖) * ‖err k‖ := by ring
      have h3 : 2 * ‖y k - z‖ + ‖err k‖ ≤ 2 * (R₀ + ‖z₀ - z‖) + E₀ :=
        add_le_add (mul_le_mul_of_nonneg_left hyz_le zero_le_two) (herr_le k)
      linarith [mul_le_mul_of_nonneg_right h3 (norm_nonneg (err k))]
    linarith
  have hqf : Optimization.IsQuasiFejerMonotone C y := fun z hz ↦
    ⟨fun k ↦ (2 * (R₀ + ‖z₀ - z‖) + E₀) * ‖err k‖, fun _ ↦ by positivity,
      herr_sum.mul_left _, fun k ↦ by
        have := hdiss_step z hz k
        have hnn : 0 ≤ ε ^ 2 * ‖(y k + err k) - T_seq k (y k + err k)‖ ^ 2 := by positivity
        linarith⟩
  have hadd := quasi_fejer_additive
    (u := fun k ↦ ‖y k - z₀‖ ^ 2)
    (b := fun k ↦ ε ^ 2 * ‖(y k + err k) - T_seq k (y k + err k)‖ ^ 2)
    (ε := fun k ↦ (2 * (R₀ + ‖z₀ - z₀‖) + E₀) * ‖err k‖)
    (fun _ ↦ sq_nonneg _) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (hdiss_step z₀ hz₀) (herr_sum.mul_left _)
  have hres_u : Tendsto (fun k ↦ ‖(y k + err k) - T_seq k (y k + err k)‖) atTop (𝓝 0) := by
    have hsq0 : Tendsto (fun k ↦ ‖(y k + err k) - T_seq k (y k + err k)‖ ^ 2) atTop (𝓝 0) := by
      have hmul := hadd.2.1.const_mul (ε ^ 2)⁻¹
      rw [mul_zero] at hmul
      exact hmul.congr fun k ↦ by rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hε.ne')]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have herr_lim : Tendsto (fun k ↦ ‖err k‖) atTop (𝓝 0) := herr_sum.tendsto_atTop_zero
  have hres_y : Tendsto (fun k ↦ ‖y k - T_seq k (y k)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using (herr_lim.const_mul 2).add hres_u)
    have hsub : y k - T_seq k (y k) = (-err k) + ((y k + err k) - T_seq k (y k + err k)) +
        (T_seq k (y k + err k) - T_seq k (y k)) := by abel
    have hT_le : ‖T_seq k (y k + err k) - T_seq k (y k)‖ ≤ ‖err k‖ := by
      simpa [add_sub_cancel_left] using hT_nonexp k (y k + err k) (y k)
    calc ‖y k - T_seq k (y k)‖
        ≤ ‖(-err k) + ((y k + err k) - T_seq k (y k + err k))‖ +
            ‖T_seq k (y k + err k) - T_seq k (y k)‖ := by rw [hsub]; exact norm_add_le _ _
      _ ≤ (‖-err k‖ + ‖(y k + err k) - T_seq k (y k + err k)‖) + ‖err k‖ :=
          add_le_add (norm_add_le _ _) hT_le
      _ = 2 * ‖err k‖ + ‖(y k + err k) - T_seq k (y k + err k)‖ := by rw [norm_neg]; ring
  have hdiff_y : Tendsto (fun k ↦ ‖y (k + 1) - y k‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using herr_lim.add (hres_u.const_mul 2))
    have hsub : y (k + 1) - y k = err k - lam k • ((y k + err k) - T_seq k (y k + err k)) := by
      rw [hy_step k, gdsaStepOp_apply, krasnoselskiiAvg_apply]; module
    have hlam_nonneg : 0 ≤ lam k := hε.le.trans (hlam k).1
    have hlam_le2 : lam k ≤ 2 := by linarith [(hlam k).2, hρ_le]
    calc ‖y (k + 1) - y k‖
        ≤ ‖err k‖ + ‖lam k • ((y k + err k) - T_seq k (y k + err k))‖ := by
          rw [hsub]; exact norm_sub_le _ _
      _ = ‖err k‖ + lam k * ‖(y k + err k) - T_seq k (y k + err k)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hlam_nonneg]
      _ ≤ ‖err k‖ + 2 * ‖(y k + err k) - T_seq k (y k + err k)‖ :=
          add_le_add_right (mul_le_mul_of_nonneg_right hlam_le2 (norm_nonneg _)) _
  have hres_I : ∀ T ∈ I, Tendsto (fun k ↦ ‖y k - T (y k)‖) atTop (𝓝 0) := by
    intro T hT
    obtain ⟨M, hM, hwin⟩ := hadm.2 T hT
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hdiff_y (η / (4 * M)) (by positivity)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hres_y (η / 2) (half_pos hη)
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    obtain ⟨n, hn, hTn⟩ := hwin k
    rw [Finset.mem_Ico] at hn
    have hTn' : T_seq n = T := hTn
    have hyn_sum : y n - y k = ∑ j ∈ Finset.range (n - k), (y (k + j + 1) - y (k + j)) := by
      simpa [Nat.add_sub_of_le hn.1, Nat.add_assoc] using
        (Finset.sum_range_sub (fun j ↦ y (k + j)) (n - k)).symm
    have hyn_le : ‖y n - y k‖ ≤ η / 4 := by
      calc ‖y n - y k‖
          ≤ ∑ j ∈ Finset.range (n - k), ‖y (k + j + 1) - y (k + j)‖ := by
            rw [hyn_sum]; exact norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range (n - k), (η / (4 * M)) := Finset.sum_le_sum fun j _ ↦ by
            have hj := hK₁ (k + j) (((le_max_left K₁ K₂).trans hk).trans (Nat.le_add_right k j))
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hj; exact hj.le
        _ = ((n - k : ℕ) : ℝ) * (η / (4 * M)) := by simp
        _ ≤ (M : ℝ) * (η / (4 * M)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
        _ = η / 4 := by field_simp [hM_pos.ne']
    have hn_res : ‖y n - T_seq n (y n)‖ < η / 2 := by
      have hn_dist := hK₂ n (((le_max_right K₁ K₂).trans hk).trans hn.1)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn_dist
    have htri : ‖y k - T (y k)‖ ≤ 2 * ‖y n - y k‖ + ‖y n - T_seq n (y n)‖ := by
      have hsplit : y k - T (y k) = (y k - y n) + (y n - T (y n)) + (T (y n) - T (y k)) := by abel
      calc ‖y k - T (y k)‖
          ≤ ‖(y k - y n) + (y n - T (y n))‖ + ‖T (y n) - T (y k)‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ ≤ (‖y k - y n‖ + ‖y n - T (y n)‖) + ‖y n - y k‖ :=
            add_le_add (norm_add_le _ _) (hI_nonexp T hT (y n) (y k))
        _ = 2 * ‖y n - y k‖ + ‖y n - T_seq n (y n)‖ := by
            rw [norm_sub_rev (y k) (y n), hTn']; ring
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]; linarith
  refine ⟨?_, ?_⟩
  · refine (hqf.exists_mem_and_tendsto_toWeakSpace_iff_clusterSet_subset hC_ne).mpr ?_
    rintro w ⟨φ, hφ, hlim⟩; rw [mem_limsupFixedSet_iff]; intro T hT
    exact (isFixedPt_of_tendsto_toWeakSpace_of_tendsto_sub_zero
      (hI_nonexp T hT).lipschitzWith_one hlim ((hres_I T hT).comp hφ.tendsto_atTop)).eq
  · intro h_shr h_reg
    have hy_bdd : Bornology.IsBounded (Set.range y) := hqf.isBounded_range hC_ne
    have hinf_I : ∀ T ∈ I, Tendsto (fun k ↦ Metric.infDist (y k) (Function.fixedPoints T))
        atTop (𝓝 0) := fun T hT ↦
      ((h_shr T hT).2 y hy_bdd (by simpa only [norm_sub_rev] using hres_I T hT)).2
    have hinf_C : Tendsto (fun k ↦ Metric.infDist (y k) C) atTop (𝓝 0) :=
      h_reg.2 y hy_bdd hinf_I
    have hcauchy : CauchySeq y := by
      rw [Metric.cauchySeq_iff]; intro δ hδ
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        ((tendsto_order.mp hinf_C).2 (δ / 4) (by positivity))
      obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp
        (herr_sum.hasSum.tendsto_sum_nat).cauchySeq (δ / 4) (by positivity)
      let N : ℕ := max N₁ N₂
      obtain ⟨z, hzC, hyNz⟩ := (Metric.infDist_lt_iff hC_ne).mp (hN₁ N (le_max_left N₁ N₂))
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have herr_bnd : ∀ k ≥ N, ∑ i ∈ Finset.Ico N k, ‖err i‖ < δ / 4 := fun k hk ↦ by
        rw [Finset.sum_Ico_eq_sub _ hk]
        have hdist := hN₂ k (le_trans (le_max_right N₁ N₂) hk) N (le_max_right N₁ N₂)
        rw [Real.dist_eq] at hdist; exact (le_abs_self _).trans_lt hdist
      have hm_z : ‖y m - z‖ < δ / 2 := by
        have h1 := hy_dist_le z hzC N m hm; rw [dist_eq_norm] at hyNz; linarith [herr_bnd m hm]
      have hn_z : ‖y n - z‖ < δ / 2 := by
        have h1 := hy_dist_le z hzC N n hn; rw [dist_eq_norm] at hyNz; linarith [herr_bnd n hn]
      calc dist (y m) (y n) = ‖(y m - z) - (y n - z)‖ := by rw [dist_eq_norm]; abel_nf
        _ ≤ ‖y m - z‖ + ‖y n - z‖ := norm_sub_le _ _
        _ < δ := by linarith
    obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hC_cl : IsClosed C := isClosed_biInter fun T hT ↦ by
      have heq : Function.fixedPoints T = (fun x ↦ T x - x) ⁻¹' {(0 : H)} := by
        ext x; rw [Function.mem_fixedPoints_iff, Set.mem_preimage, Set.mem_singleton_iff,
          sub_eq_zero, eq_comm]
      rw [heq]; exact isClosed_singleton.preimage ((hI_nonexp T hT).continuous.sub continuous_id)
    have hcont : Tendsto (fun k ↦ Metric.infDist (y k) C) atTop (𝓝 (Metric.infDist xStar C)) :=
      ((Metric.continuous_infDist_pt C).tendsto xStar).comp hxStar
    exact ⟨xStar, (hC_cl.mem_iff_infDist_zero hC_ne).mpr (tendsto_nhds_unique hcont hinf_C),
      hxStar⟩

section Theorem222

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Weak convergence of the unperturbed GDSA sequence `gdsaSeq U q Ω ω lam x₀` to a point
in $C = \bigcap_{S \in I} \mathrm{Fix}(S)$ under $\limsup$-admissibility and
$\lambda_k \in [\varepsilon, 1 + \rho_{\{U_i\}_{i=1}^m} - \varepsilon]$. -/
theorem gdsaSeq_tendsto_weak {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ} {lam : ℕ → ℝ}
    {ε : ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i) (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hq_pos : ∀ k, 0 < q k) (hq_bdd : BddAbove (Set.range q))
    (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hC : (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))).Nonempty)
    (hadm : IsLimsupAdmissible (fun k ↦ stringAvgOp U (Ω k) (ω k)))
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε)) (x₀ : H) :
    ∃ xStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
      Tendsto (fun k ↦ toWeakSpace ℝ H (gdsaSeq U q Ω ω lam x₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) :=
  (gdsa_perturbed_converge_aux hm hα hU hq_pos hq_bdd hω_pos hω_sum hC hadm hε hlam
    (err := fun _ ↦ 0) (by simpa only [norm_zero] using summable_zero)
    (fun k ↦ by rw [add_zero]; rfl)).1

/-- Strong convergence of the unperturbed GDSA sequence `gdsaSeq U q Ω ω lam x₀` to a point
in $C$ when every $T \in I$ is approximately shrinking and $\{\mathrm{Fix}(T)\}_{T \in I}$ is
boundedly regular. -/
theorem gdsaSeq_tendsto_strong {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ} {lam : ℕ → ℝ}
    {ε : ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i) (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hq_pos : ∀ k, 0 < q k) (hq_bdd : BddAbove (Set.range q))
    (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hC : (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))).Nonempty)
    (hadm : IsLimsupAdmissible (fun k ↦ stringAvgOp U (Ω k) (ω k)))
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε))
    (h_shr : ∀ T ∈ opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)), IsApproxShrinking T)
    (h_reg : IsBoundedlyRegular (opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)))
      Function.fixedPoints) (x₀ : H) :
    ∃ xStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
      Tendsto (gdsaSeq U q Ω ω lam x₀) atTop (𝓝 xStar) :=
  (gdsa_perturbed_converge_aux hm hα hU hq_pos hq_bdd hω_pos hω_sum hC hadm hε hlam
    (err := fun _ ↦ 0) (by simpa only [norm_zero] using summable_zero)
    (fun k ↦ by rw [add_zero]; rfl)).2 h_shr h_reg

/-- Weak convergence of any bounded-perturbation iterate `perturbedAlgoIter (gdsaStepOp ...)`
under the GDSA assumptions. -/
theorem perturbedAlgoIter_gdsaStepOp_tendsto_weak {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H}
    {q : ℕ → ℕ} {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    {lam : ℕ → ℝ} {ε : ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i)) (hq_pos : ∀ k, 0 < q k)
    (hq_bdd : BddAbove (Set.range q)) (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t)
    (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hC : (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))).Nonempty)
    (hadm : IsLimsupAdmissible (fun k ↦ stringAvgOp U (Ω k) (ω k)))
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε))
    {β : ℕ → ℝ} {v : ℕ → H} (hper : IsBoundedPerturbation β v) (y₀ : H) :
    ∃ yStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
      Tendsto (fun k ↦ toWeakSpace ℝ H (perturbedAlgoIter (gdsaStepOp U q Ω ω lam) β v y₀ k))
        atTop (𝓝 (toWeakSpace ℝ H yStar)) :=
  (gdsa_perturbed_converge_aux hm hα hU hq_pos hq_bdd hω_pos hω_sum hC hadm hε hlam
    hper.summable_norm_smul (fun _ ↦ rfl)).1

/-- The GDSA step operator sequence `gdsaStepOp U q Ω ω lam` is weakly bounded perturbations
resilient with respect to $C = \bigcap_{S \in I} \mathrm{Fix}(S)$. -/
theorem gdsaStepOp_isWeaklyBoundedPerturbationResilient {m : ℕ} {α : Fin m → ℝ}
    {U : Fin m → H → H} {q : ℕ → ℕ} {Ω : ∀ k, Finset (Fin (q k) → Fin m)}
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ} {lam : ℕ → ℝ} {ε : ℝ}
    (hm : 0 < m) (hα : ∀ i, 0 < α i) (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hq_pos : ∀ k, 0 < q k) (hq_bdd : BddAbove (Set.range q))
    (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hC : (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))).Nonempty)
    (hadm : IsLimsupAdmissible (fun k ↦ stringAvgOp U (Ω k) (ω k)))
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε)) :
    IsWeaklyBoundedPerturbationResilient (gdsaStepOp U q Ω ω lam)
      (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))) :=
  fun _ _ _ hper y₀ ↦
    perturbedAlgoIter_gdsaStepOp_tendsto_weak hm hα hU hq_pos hq_bdd hω_pos hω_sum hC hadm hε hlam
      hper y₀

/-- Strong convergence of any bounded-perturbation iterate `perturbedAlgoIter (gdsaStepOp ...)`
under approximate shrinking and bounded regularity. -/
theorem perturbedAlgoIter_gdsaStepOp_tendsto_strong {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H}
    {q : ℕ → ℕ} {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    {lam : ℕ → ℝ} {ε : ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i)) (hq_pos : ∀ k, 0 < q k)
    (hq_bdd : BddAbove (Set.range q)) (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t)
    (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hC : (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))).Nonempty)
    (hadm : IsLimsupAdmissible (fun k ↦ stringAvgOp U (Ω k) (ω k)))
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε))
    (h_shr : ∀ T ∈ opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)), IsApproxShrinking T)
    (h_reg : IsBoundedlyRegular (opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)))
      Function.fixedPoints) {β : ℕ → ℝ} {v : ℕ → H}
    (hper : IsBoundedPerturbation β v) (y₀ : H) :
    ∃ yStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
      Tendsto (perturbedAlgoIter (gdsaStepOp U q Ω ω lam) β v y₀) atTop (𝓝 yStar) :=
  (gdsa_perturbed_converge_aux hm hα hU hq_pos hq_bdd hω_pos hω_sum hC hadm hε hlam
    hper.summable_norm_smul (fun _ ↦ rfl)).2 h_shr h_reg

/-- The GDSA step operator sequence `gdsaStepOp U q Ω ω lam` is strongly bounded perturbations
resilient with respect to $C$ when every $T \in I$ is approximately shrinking and
$\{\mathrm{Fix}(T)\}_{T \in I}$ is boundedly regular. -/
theorem gdsaStepOp_isBoundedPerturbationResilient {m : ℕ} {α : Fin m → ℝ}
    {U : Fin m → H → H} {q : ℕ → ℕ} {Ω : ∀ k, Finset (Fin (q k) → Fin m)}
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ} {lam : ℕ → ℝ} {ε : ℝ}
    (hm : 0 < m) (hα : ∀ i, 0 < α i) (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hq_pos : ∀ k, 0 < q k) (hq_bdd : BddAbove (Set.range q))
    (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hC : (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))).Nonempty)
    (hadm : IsLimsupAdmissible (fun k ↦ stringAvgOp U (Ω k) (ω k)))
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε))
    (h_shr : ∀ T ∈ opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)), IsApproxShrinking T)
    (h_reg : IsBoundedlyRegular (opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)))
      Function.fixedPoints) :
    IsBoundedPerturbationResilient (gdsaStepOp U q Ω ω lam)
      (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))) :=
  fun _ _ _ hper y₀ ↦
    perturbedAlgoIter_gdsaStepOp_tendsto_strong hm hα hU hq_pos hq_bdd hω_pos hω_sum hC hadm hε
      hlam h_shr h_reg hper y₀

end Theorem222

section Remark223AndCorollary224

/-- Whenever $m > 0$, $q_0 > 0$, $q$ is bounded above, and
$\alpha_i \in (0, 2(\mathcal{M}+1)^{-1}]$ for every $i$, we have `gdsaRho α q = 1`. -/
theorem gdsaRho_eq_one_of_le {m : ℕ} {α : Fin m → ℝ} {q : ℕ → ℕ}
    (hm : 0 < m) (hq0 : 0 < q 0) (hq_bdd : BddAbove (Set.range q))
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) (2 * ((gdsaMaxLen q : ℝ) + 1)⁻¹)) :
    gdsaRho α q = 1 := by
  have hM_pos : 0 < (gdsaMaxLen q : ℝ) := Nat.cast_pos.mpr (gdsaMaxLen_pos hq0 hq_bdd)
  have hM1_pos : 0 < (gdsaMaxLen q : ℝ) + 1 := by positivity
  rw [gdsaRho_eq hm α q]
  refine min_eq_right ?_
  have hle : (gdsaMaxLen q : ℝ) ≤
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
        (fun i ↦ (2 - α i) * (α i)⁻¹) := by
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    have hi_pos : 0 < α i := (hα i).1
    have hinv : ((gdsaMaxLen q : ℝ) + 1) / 2 ≤ (α i)⁻¹ := by
      have h1 : 2⁻¹ * ((gdsaMaxLen q : ℝ) + 1) = (2 * ((gdsaMaxLen q : ℝ) + 1)⁻¹)⁻¹ := by
        field_simp
      rw [div_eq_mul_inv, mul_comm, h1]
      exact inv_anti₀ hi_pos (hα i).2
    have hcalc : (2 - α i) * (α i)⁻¹ = 2 * (α i)⁻¹ - 1 := by field_simp [hi_pos.ne']
    rw [hcalc]; linarith
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hM_pos.le)
  rwa [inv_mul_cancel₀ hM_pos.ne'] at hmul

/-- Whenever $m > 0$, $q_0 > 0$, $q$ is bounded above, and
$\alpha_i = 2(\mathcal{M}+1)^{-1}$ for every $i$, we have `gdsaRho α q = 1`. -/
theorem gdsaRho_eq_one_of_two_div_succ_maxLen {m : ℕ} {α : Fin m → ℝ} {q : ℕ → ℕ}
    (hm : 0 < m) (hq0 : 0 < q 0) (hq_bdd : BddAbove (Set.range q))
    (hα : ∀ i, α i = 2 * ((gdsaMaxLen q : ℝ) + 1)⁻¹) : gdsaRho α q = 1 :=
  gdsaRho_eq_one_of_le hm hq0 hq_bdd fun i ↦ by rw [hα i]; exact ⟨by positivity, le_rfl⟩

/-- Every nonexpansive operator on a real inner product space is $2$-relaxed firmly
nonexpansive. -/
theorem isRelaxedFirmlyNonexpansive_two_of_isNonexpansive {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {U : H → H} (hU : IsNonexpansive U) :
    IsRelaxedFirmlyNonexpansive 2 U := by
  refine ⟨⟨zero_le_two, le_rfl⟩, krasnoselskiiAvg (2⁻¹ : ℝ) U, ?_, ?_⟩
  · refine isFirmlyNonexpansive_iff_exists_half_id_add_isNonexpansive.mpr
      ⟨U, hU, funext fun x ↦ ?_⟩
    rw [krasnoselskiiAvg_apply]; module
  · rw [krasnoselskiiAvg_krasnoselskiiAvg]; norm_num

/-- Whenever $m > 0$ and $\alpha_i = 2$ for every $i$, we have `gdsaRho α q = 0`. -/
theorem gdsaRho_eq_zero_of_two {m : ℕ} {α : Fin m → ℝ} (q : ℕ → ℕ)
    (hm : 0 < m) (hα : ∀ i, α i = 2) : gdsaRho α q = 0 := by
  rw [gdsaRho_eq hm α q]
  have hinf :
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
        (fun i ↦ (2 - α i) * (α i)⁻¹) = 0 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ by simp [hα i])
    exact (Finset.inf'_le (fun i ↦ (2 - α i) * (α i)⁻¹)
      (Finset.mem_univ (⟨0, hm⟩ : Fin m))).trans_eq (by simp [hα])
  rw [hinf, mul_zero]; exact min_eq_left zero_le_one

private lemma finiteDimensional_gdsa_regular {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {m : ℕ} {α : Fin m → ℝ}
    {U : Fin m → H → H} {q : ℕ → ℕ} {Ω : ∀ k, Finset (Fin (q k) → Fin m)}
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i)) (hq_pos : ∀ k, 0 < q k)
    (hq_bdd : BddAbove (Set.range q)) (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t)
    (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hC : (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))).Nonempty) :
    (∀ T ∈ opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)), IsApproxShrinking T) ∧
      IsBoundedlyRegular (opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)))
        Function.fixedPoints := by
  have hnonexp : ∀ T ∈ opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)), IsNonexpansive T := by
    intro T hT
    obtain ⟨k, -, rfl⟩ := mem_opLimsupSet_iff.mp hT 0
    exact isNonexpansive_stringAvgOp hm hα hU hq_pos hq_bdd hω_pos hω_sum k
  refine ⟨fun T hT ↦ isApproxShrinking_of_finiteDimensional
    (hnonexp T hT).isQuasiNonexpansive (hnonexp T hT).continuous, ?_⟩
  refine isBoundedlyRegular_of_finiteDimensional (fun T hT ↦ ?_) hC
  have heq : Function.fixedPoints T = (fun x ↦ T x - x) ⁻¹' {(0 : H)} := by
    ext x; rw [Function.mem_fixedPoints_iff, Set.mem_preimage, Set.mem_singleton_iff,
      sub_eq_zero, eq_comm]
  rw [heq]; exact isClosed_singleton.preimage ((hnonexp T hT).continuous.sub continuous_id)

/-- On a finite-dimensional real Hilbert space, `gdsaSeq U q Ω ω lam x₀` converges strongly
to a point in $C = \bigcap_{S \in I} \mathrm{Fix}(S)$. -/
theorem gdsaSeq_tendsto_strong_of_finiteDimensional {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    {lam : ℕ → ℝ} {ε : ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i)) (hq_pos : ∀ k, 0 < q k)
    (hq_bdd : BddAbove (Set.range q)) (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t)
    (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hC : (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))).Nonempty)
    (hadm : IsLimsupAdmissible (fun k ↦ stringAvgOp U (Ω k) (ω k)))
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε)) (x₀ : H) :
    ∃ xStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
      Tendsto (gdsaSeq U q Ω ω lam x₀) atTop (𝓝 xStar) :=
  have hreg := finiteDimensional_gdsa_regular hm hα hU hq_pos hq_bdd hω_pos hω_sum hC
  gdsaSeq_tendsto_strong hm hα hU hq_pos hq_bdd hω_pos hω_sum hC hadm hε hlam hreg.1 hreg.2 x₀

/-- On a finite-dimensional real Hilbert space, `gdsaStepOp U q Ω ω lam` is strongly bounded
perturbations resilient with respect to $C$. -/
theorem gdsaStepOp_isBoundedPerturbationResilient_of_finiteDimensional {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    {lam : ℕ → ℝ} {ε : ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i)) (hq_pos : ∀ k, 0 < q k)
    (hq_bdd : BddAbove (Set.range q)) (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t)
    (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hC : (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))).Nonempty)
    (hadm : IsLimsupAdmissible (fun k ↦ stringAvgOp U (Ω k) (ω k)))
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε)) :
    IsBoundedPerturbationResilient (gdsaStepOp U q Ω ω lam)
      (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))) :=
  have hreg := finiteDimensional_gdsa_regular hm hα hU hq_pos hq_bdd hω_pos hω_sum hC
  gdsaStepOp_isBoundedPerturbationResilient hm hα hU hq_pos hq_bdd hω_pos hω_sum hC hadm hε hlam
    hreg.1 hreg.2

/-- Weak convergence of the superiorized GDSA sequence `supGDSASeq` to a point in $C$ under
$\limsup$-admissibility and summable subgradient perturbations. -/
theorem supGDSASeq_tendsto_weak {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    {lam : ℕ → ℝ} {ε : ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i)) (hq_pos : ∀ k, 0 < q k)
    (hq_bdd : BddAbove (Set.range q)) (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t)
    (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hC : (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))).Nonempty)
    (hadm : IsLimsupAdmissible (fun k ↦ stringAvgOp U (Ω k) (ω k)))
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε))
    {φ : H → ℝ} {N : ℕ → ℕ} {β : ∀ k, Fin (N k) → ℝ} {sel : ∀ k, Fin (N k) → H → H}
    (hN : ∀ k, 0 < N k) (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n)
    (hβ_sum : Summable (fun k ↦ ∑ n : Fin (N k), β k n))
    (hsel : IsSubgradSelection φ sel) (y₀ : H) :
    ∃ yStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
      Tendsto (fun k ↦ toWeakSpace ℝ H (supGDSASeq U q Ω ω lam φ N β sel y₀ k))
        atTop (𝓝 (toWeakSpace ℝ H yStar)) := by
  have heq := supGDSASeq_eq_perturbedAlgoIter U q Ω ω lam φ β sel hN hβ_pos y₀
  dsimp only at heq; rw [heq]
  exact perturbedAlgoIter_gdsaStepOp_tendsto_weak hm hα hU hq_pos hq_bdd hω_pos hω_sum hC hadm
    hε hlam (isBoundedPerturbation_supGDSA U q Ω ω lam hN hβ_pos hβ_sum hsel y₀) y₀

/-- Strong convergence of the superiorized GDSA sequence `supGDSASeq` to a point in $C$ when
every $T \in I$ is approximately shrinking and $\{\mathrm{Fix}(T)\}_{T \in I}$ is boundedly
regular. -/
theorem supGDSASeq_tendsto_strong {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    {lam : ℕ → ℝ} {ε : ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i)) (hq_pos : ∀ k, 0 < q k)
    (hq_bdd : BddAbove (Set.range q)) (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t)
    (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hC : (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))).Nonempty)
    (hadm : IsLimsupAdmissible (fun k ↦ stringAvgOp U (Ω k) (ω k)))
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε))
    (h_shr : ∀ T ∈ opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)), IsApproxShrinking T)
    (h_reg : IsBoundedlyRegular (opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)))
      Function.fixedPoints) {φ : H → ℝ} {N : ℕ → ℕ} {β : ∀ k, Fin (N k) → ℝ}
    {sel : ∀ k, Fin (N k) → H → H} (hN : ∀ k, 0 < N k) (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n)
    (hβ_sum : Summable (fun k ↦ ∑ n : Fin (N k), β k n))
    (hsel : IsSubgradSelection φ sel) (y₀ : H) :
    ∃ yStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
      Tendsto (supGDSASeq U q Ω ω lam φ N β sel y₀) atTop (𝓝 yStar) := by
  have heq := supGDSASeq_eq_perturbedAlgoIter U q Ω ω lam φ β sel hN hβ_pos y₀
  dsimp only at heq; rw [heq]
  exact perturbedAlgoIter_gdsaStepOp_tendsto_strong hm hα hU hq_pos hq_bdd hω_pos hω_sum hC hadm
    hε hlam h_shr h_reg (isBoundedPerturbation_supGDSA U q Ω ω lam hN hβ_pos hβ_sum hsel y₀) y₀

end Remark223AndCorollary224

end ConvergenceAndResilience

end Papers.arxiv_2607_26489
