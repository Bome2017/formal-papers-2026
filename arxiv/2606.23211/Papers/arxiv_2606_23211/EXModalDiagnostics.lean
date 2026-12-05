module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angela Monti, Fasma Diele, Carmela Marangi,
   "Turing-region preservation in matrix-oriented splitting methods for reaction-diffusion
   systems", arXiv:2606.23211, https://arxiv.org/abs/2606.23211. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_23211.ContinuousTuring
public import Papers.arxiv_2606_23211.IEAlgebraicDiagnostics
public import Papers.arxiv_2606_23211.JuryCriteria
public import Papers.arxiv_2606_23211.SchemeAnalysis
public import Papers.arxiv_2606_23211.SplittingSchemes
public import Papers.arxiv_2606_23211.TensorDiscretization
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Papers.arxiv_2606_23211.JuryAsymptotics
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.NhdsWithin

/-!
# `EX-S` Fixed-Mesh Modal Diagnostics, Margins, and Small-`h_t` Recovery

Retained positive Neumann modal sets `\Lambda_h` and `\Lambda_h^M`, retained Turing bands
`\mathcal T_h^M`, the fixed-mesh fully discrete Turing instability region
`\mathcal D_{h,M}^{EX-\mathcal S}(h_t)` (`\eqref{eq:D_EX_modal_section7}`), five-colour
parameter-plane maps, all-mode and Turing-band modal margins
(`\eqref{eq:EX_margins_example1}`–`\eqref{eq:EX_margins_example2}`), and small-`h_t` recovery
on retained Turing modes (`arXiv:2606.23211`, Section `\ref{subsec:EX_modal_diagnostics}`).

## Main declarations

* `ecdfPosModesFinset`, `ecdfPosModes`, `ecdfRetainedModesFinset`, `ecdfRetainedModes`,
  `ecdfRetainedTuringFinset`, `ecdfRetainedTuringModes`.
* `ecdfNeumannModeEig_sq_zero_mem_retained`, `ecdfNeumannModeEig_sq_one_one_mem_retained`.
* `exModalCriterion`, `exModalCriterion_iff_hasDiscreteTuringInstabilityOn`,
  `exModalCriterion_iff_exists_exGenPoly_neg`.
* `gmEXModalTuringRegion`, `mem_gmEXModalTuringRegion_iff_discreteTuring`, `gmEXRegionColour`.
* `exModalMargin`, `exMarginOneAll`, `exMarginOneTuring`, `exMarginTwo`.
* `exModalCriterion_eventually_of_mode_turing`, `gmEXRegionColour_eventually_green_of_mode_turing`,
  `not_exModalCriterion_eventually_of_forall_turingPoly_pos`,
  `gmEXRegionColour_eventually_grey_of_forall_turingPoly_pos`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2606.23211`):
  `\label{subsec:EX_modal_diagnostics}` (`\eqref{eq:EX_Jury_section7}`,
  `\eqref{eq:EX_generalized_polynomial_section7}`, `\eqref{eq:D_EX_modal_section7}`),
  `\label{subsubsec:EX_margins_benchmarks}` (`\eqref{eq:EX_margins_example1}`–
  `\eqref{eq:EX_margins_example2}`), and `\label{subsubsec:EX_region_maps}`.

## Formalization Notes

None for the `EX-S` modal diagnostics and margin definitions.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_23211

open Matrix
open scoped Topology

/-! ### 1. Positive and Retained ECDF Neumann Modal Sets (`\Lambda_h`, `\Lambda_h^M`) -/

/-- Finite set `\Lambda_h = \{\mu_{ij} > 0\}` of strictly positive ECDF Neumann Laplacian
eigenvalues on an `Nx × Ny` grid with step sizes `(hₓ, hᵧ)`. -/
def ecdfPosModesFinset (Nx Ny : ℕ) (hₓ hᵧ : ℝ) : Finset ℝ :=
  ((Finset.univ : Finset (Fin Nx × Fin Ny)).image
    fun ij ↦ ecdfNeumannModeEig Nx Ny hₓ hᵧ ij.1 ij.2).filter (0 < ·)

/-- Positive modal set `\Lambda_h` viewed as a `Set ℝ`. -/
def ecdfPosModes (Nx Ny : ℕ) (hₓ hᵧ : ℝ) : Set ℝ :=
  ↑(ecdfPosModesFinset Nx Ny hₓ hᵧ)

/-- Definitional unfolding of `ecdfPosModesFinset`. -/
theorem ecdfPosModesFinset_def (Nx Ny : ℕ) (hₓ hᵧ : ℝ) :
    ecdfPosModesFinset Nx Ny hₓ hᵧ =
      ((Finset.univ : Finset (Fin Nx × Fin Ny)).image
        fun ij ↦ ecdfNeumannModeEig Nx Ny hₓ hᵧ ij.1 ij.2).filter (0 < ·) := rfl

/-- Definitional unfolding of `ecdfPosModes`. -/
theorem ecdfPosModes_def (Nx Ny : ℕ) (hₓ hᵧ : ℝ) :
    ecdfPosModes Nx Ny hₓ hᵧ = ↑(ecdfPosModesFinset Nx Ny hₓ hᵧ) := rfl

/-- Membership characterization for `ecdfPosModesFinset`. -/
@[simp, grind =] theorem mem_ecdfPosModesFinset_iff {Nx Ny : ℕ} {hₓ hᵧ μ : ℝ} :
    μ ∈ ecdfPosModesFinset Nx Ny hₓ hᵧ ↔
      (∃ i : Fin Nx, ∃ j : Fin Ny, ecdfNeumannModeEig Nx Ny hₓ hᵧ i j = μ) ∧ 0 < μ := by
  simp [ecdfPosModesFinset_def, Prod.exists]

/-- Membership characterization for `ecdfPosModes`. -/
theorem mem_ecdfPosModes_iff {Nx Ny : ℕ} {hₓ hᵧ μ : ℝ} :
    μ ∈ ecdfPosModes Nx Ny hₓ hᵧ ↔ μ ∈ ecdfPosModesFinset Nx Ny hₓ hᵧ := Iff.rfl

/-- Every mode in `ecdfPosModesFinset` is strictly positive. -/
theorem pos_of_mem_ecdfPosModesFinset {Nx Ny : ℕ} {hₓ hᵧ μ : ℝ}
    (hμ : μ ∈ ecdfPosModesFinset Nx Ny hₓ hᵧ) : 0 < μ :=
  (mem_ecdfPosModesFinset_iff.mp hμ).2

/-- Finite set `\Lambda_h^M` of the first `M` positive ECDF Neumann eigenvalues sorted in
ascending order. -/
def ecdfRetainedModesFinset (Nx Ny M : ℕ) (hₓ hᵧ : ℝ) : Finset ℝ :=
  (((ecdfPosModesFinset Nx Ny hₓ hᵧ).sort (· ≤ ·)).take M).toFinset

/-- Retained modal set `\Lambda_h^M` viewed as a `Set ℝ`. -/
def ecdfRetainedModes (Nx Ny M : ℕ) (hₓ hᵧ : ℝ) : Set ℝ :=
  ↑(ecdfRetainedModesFinset Nx Ny M hₓ hᵧ)

/-- Definitional unfolding of `ecdfRetainedModesFinset`. -/
theorem ecdfRetainedModesFinset_def (Nx Ny M : ℕ) (hₓ hᵧ : ℝ) :
    ecdfRetainedModesFinset Nx Ny M hₓ hᵧ =
      (((ecdfPosModesFinset Nx Ny hₓ hᵧ).sort (· ≤ ·)).take M).toFinset := rfl

/-- Definitional unfolding of `ecdfRetainedModes`. -/
theorem ecdfRetainedModes_def (Nx Ny M : ℕ) (hₓ hᵧ : ℝ) :
    ecdfRetainedModes Nx Ny M hₓ hᵧ = ↑(ecdfRetainedModesFinset Nx Ny M hₓ hᵧ) := rfl

@[simp, grind =] theorem mem_ecdfRetainedModes_iff {Nx Ny M : ℕ} {hₓ hᵧ μ : ℝ} :
    μ ∈ ecdfRetainedModes Nx Ny M hₓ hᵧ ↔ μ ∈ ecdfRetainedModesFinset Nx Ny M hₓ hᵧ := Iff.rfl

/-- Inclusion `\Lambda_h^M ⊆ \Lambda_h`. -/
theorem ecdfRetainedModesFinset_subset_pos (Nx Ny M : ℕ) (hₓ hᵧ : ℝ) :
    ecdfRetainedModesFinset Nx Ny M hₓ hᵧ ⊆ ecdfPosModesFinset Nx Ny hₓ hᵧ := by
  intro μ hμ
  rw [ecdfRetainedModesFinset_def, List.mem_toFinset] at hμ
  exact (Finset.mem_sort (r := (· ≤ ·))).mp (List.mem_of_mem_take hμ)

/-- Every retained mode is strictly positive. -/
theorem pos_of_mem_ecdfRetainedModesFinset {Nx Ny M : ℕ} {hₓ hᵧ μ : ℝ}
    (hμ : μ ∈ ecdfRetainedModesFinset Nx Ny M hₓ hᵧ) : 0 < μ :=
  pos_of_mem_ecdfPosModesFinset (ecdfRetainedModesFinset_subset_pos Nx Ny M hₓ hᵧ hμ)

/-- Cardinality bound `|\Lambda_h^M| ≤ M`. -/
theorem ecdfRetainedModesFinset_card_le (Nx Ny M : ℕ) (hₓ hᵧ : ℝ) :
    (ecdfRetainedModesFinset Nx Ny M hₓ hᵧ).card ≤ M := by
  rw [ecdfRetainedModesFinset_def]
  exact le_trans (List.toFinset_card_le _) (List.length_take_le _ _)

/-- Rank membership criterion: a positive mode `μ ∈ \Lambda_h` belongs to `\Lambda_h^M` whenever
fewer than `M` positive modes lie strictly below `μ`. -/
theorem mem_ecdfRetainedModesFinset_of_count_lt {Nx Ny M : ℕ} {hₓ hᵧ μ : ℝ}
    (hμ : μ ∈ ecdfPosModesFinset Nx Ny hₓ hᵧ)
    (hcnt : ((ecdfPosModesFinset Nx Ny hₓ hᵧ).filter (· < μ)).card < M) :
    μ ∈ ecdfRetainedModesFinset Nx Ny M hₓ hᵧ := by
  set s := ecdfPosModesFinset Nx Ny hₓ hᵧ
  set l := s.sort (· ≤ ·)
  have hmem_l : μ ∈ l := (Finset.mem_sort (r := (· ≤ ·))).mpr hμ
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem_l
  have hnodup : l.Nodup := s.sort_nodup (· ≤ ·)
  have hpair : l.Pairwise (· ≤ ·) := s.pairwise_sort (· ≤ ·)
  let f : Fin idx → ℝ := fun j ↦ l[j.1]'(Nat.lt_trans j.isLt hidx)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hinj := List.nodup_iff_injective_getElem.mp hnodup
    have heq := @hinj ⟨a.1, Nat.lt_trans a.isLt hidx⟩
      ⟨b.1, Nat.lt_trans b.isLt hidx⟩ hab
    exact Fin.ext (Fin.mk.inj heq)
  have hf_sub : Finset.univ.image f ⊆ s.filter (· < μ) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    rw [Finset.mem_filter]
    have hmem_s : f j ∈ s := (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem _)
    have hle : f j ≤ μ := by
      rw [← hget]
      exact (List.pairwise_iff_getElem.mp hpair) j.1 idx (Nat.lt_trans j.isLt hidx) hidx j.isLt
    have hne : f j ≠ μ := by
      rw [← hget]
      intro heq
      have hinj := List.nodup_iff_injective_getElem.mp hnodup
      have hidx_eq := @hinj ⟨j.1, Nat.lt_trans j.isLt hidx⟩ ⟨idx, hidx⟩ heq
      exact (Nat.ne_of_lt j.isLt) (Fin.mk.inj hidx_eq)
    exact ⟨hmem_s, lt_of_le_of_ne hle hne⟩
  have hidx_le : idx ≤ (s.filter (· < μ)).card := by
    calc idx = (Finset.univ : Finset (Fin idx)).card := (Finset.card_fin idx).symm
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (s.filter (· < μ)).card := Finset.card_le_card hf_sub
  have hidx_lt_M : idx < M := lt_of_le_of_lt hidx_le hcnt
  rw [ecdfRetainedModesFinset_def, List.mem_toFinset, List.mem_take_iff_getElem]
  exact ⟨idx, lt_min hidx_lt_M hidx, hget⟩

/-- On an `N × N` grid with `h ≠ 0`, `ecdfNeumannModeEig N N h h k l` is strictly positive
whenever `k.1 ≠ 0 ∨ l.1 ≠ 0`. -/
theorem ecdfNeumannModeEig_sq_pos {N : ℕ} {h : ℝ} (hh : h ≠ 0) {k l : Fin N}
    (hkl : k.1 ≠ 0 ∨ l.1 ≠ 0) : 0 < ecdfNeumannModeEig N N h h k l := by
  have : NeZero N := ⟨(Nat.zero_lt_of_lt k.isLt).ne'⟩
  have hh2 : 0 < h ^ (-2 : ℤ) := by
    rw [_root_.zpow_neg]
    exact inv_pos.mpr (sq_pos_of_ne_zero (by simpa using hh))
  have hk_nn : 0 ≤ Matrix.neumannLaplacian1DEig N k := Matrix.neumannLaplacian1DEig_nonneg N k
  have hl_nn : 0 ≤ Matrix.neumannLaplacian1DEig N l := Matrix.neumannLaplacian1DEig_nonneg N l
  rw [ecdfNeumannModeEig_def]
  rcases hkl with hk | hl
  · have hpos : 0 < Matrix.neumannLaplacian1DEig N k :=
      Matrix.neumannLaplacian1DEig_pos_of_ne_zero (Fin.ne_of_val_ne hk)
    nlinarith
  · have hpos : 0 < Matrix.neumannLaplacian1DEig N l :=
      Matrix.neumannLaplacian1DEig_pos_of_ne_zero (Fin.ne_of_val_ne hl)
    nlinarith

/-- On a square `N × N` grid (`h ≠ 0`), mode `(k, 0)` with `0 < k.1` and `k.1 ^ 2 ≤ M` is
guaranteed to lie in the retained modal set `\Lambda_h^M`. -/
theorem ecdfNeumannModeEig_sq_zero_mem_retained {N M : ℕ} {h : ℝ} (hh : h ≠ 0)
    {k : Fin N} (hk : 0 < k.1) (hM : k.1 ^ 2 ≤ M) :
    ecdfNeumannModeEig N N h h k ⟨0, Nat.zero_lt_of_lt k.isLt⟩ ∈
      ecdfRetainedModesFinset N N M h h := by
  have : NeZero N := ⟨(Nat.zero_lt_of_lt k.isLt).ne'⟩
  have hzero : (⟨0, Nat.zero_lt_of_lt k.isLt⟩ : Fin N) = 0 := Fin.ext rfl
  rw [hzero]
  have hpos : 0 < ecdfNeumannModeEig N N h h k 0 :=
    ecdfNeumannModeEig_sq_pos hh (Or.inl hk.ne')
  have hmem_pos : ecdfNeumannModeEig N N h h k 0 ∈ ecdfPosModesFinset N N h h :=
    mem_ecdfPosModesFinset_iff.mpr ⟨⟨k, 0, rfl⟩, hpos⟩
  have hh2 : 0 < h ^ (-2 : ℤ) := by
    rw [_root_.zpow_neg]; exact inv_pos.mpr (sq_pos_of_ne_zero (by simpa using hh))
  set S : Finset (ℕ × ℕ) := (Finset.range k.1 ×ˢ Finset.range k.1).erase (0, 0)
  have hsub : (ecdfPosModesFinset N N h h).filter (· < ecdfNeumannModeEig N N h h k 0) ⊆
      S.image fun ab ↦
        if ha : ab.1 < N then if hb : ab.2 < N then
          ecdfNeumannModeEig N N h h ⟨ab.1, ha⟩ ⟨ab.2, hb⟩ else 0 else 0 := by
    intro μ hμ
    rw [Finset.mem_filter, mem_ecdfPosModesFinset_iff] at hμ
    rcases hμ with ⟨⟨⟨i, j, hij⟩, hμpos⟩, hμlt⟩
    rw [← hij, ecdfNeumannModeEig_def, ecdfNeumannModeEig_def, Matrix.neumannLaplacian1DEig_zero,
      mul_zero, add_zero] at hμlt
    have hi_eig : Matrix.neumannLaplacian1DEig N i < Matrix.neumannLaplacian1DEig N k := by
      have hj_nn : 0 ≤ h ^ (-2 : ℤ) * Matrix.neumannLaplacian1DEig N j :=
        mul_nonneg hh2.le (Matrix.neumannLaplacian1DEig_nonneg N j)
      have hmul : h ^ (-2 : ℤ) * Matrix.neumannLaplacian1DEig N i <
          h ^ (-2 : ℤ) * Matrix.neumannLaplacian1DEig N k := by linarith
      exact (mul_lt_mul_iff_right₀ hh2).mp hmul
    have hj_eig : Matrix.neumannLaplacian1DEig N j < Matrix.neumannLaplacian1DEig N k := by
      have hi_nn : 0 ≤ h ^ (-2 : ℤ) * Matrix.neumannLaplacian1DEig N i :=
        mul_nonneg hh2.le (Matrix.neumannLaplacian1DEig_nonneg N i)
      have hmul : h ^ (-2 : ℤ) * Matrix.neumannLaplacian1DEig N j <
          h ^ (-2 : ℤ) * Matrix.neumannLaplacian1DEig N k := by linarith
      exact (mul_lt_mul_iff_right₀ hh2).mp hmul
    have hik : i.1 < k.1 :=
      (Matrix.strictMono_neumannLaplacian1DEig N).lt_iff_lt.mp hi_eig
    have hjk : j.1 < k.1 :=
      (Matrix.strictMono_neumannLaplacian1DEig N).lt_iff_lt.mp hj_eig
    have hne0 : (i.1, j.1) ≠ (0, 0) := by
      intro h0
      have hi0 : i = 0 := Fin.ext (Prod.ext_iff.mp h0).1
      have hj0 : j = 0 := Fin.ext (Prod.ext_iff.mp h0).2
      rw [← hij, hi0, hj0, ecdfNeumannModeEig_def, Matrix.neumannLaplacian1DEig_zero,
        mul_zero, add_zero] at hμpos
      exact lt_irrefl 0 hμpos
    refine Finset.mem_image.mpr ⟨(i.1, j.1), ?_, ?_⟩
    · rw [Finset.mem_erase, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨hne0, hik, hjk⟩
    · simp only [i.isLt, j.isLt, ↓reduceDIte, Fin.eta]
      exact hij
  have hS_card : S.card = k.1 * k.1 - 1 := by
    have h00 : (0, 0) ∈ Finset.range k.1 ×ˢ Finset.range k.1 := by
      rw [Finset.mem_product, Finset.mem_range]; exact ⟨hk, hk⟩
    rw [Finset.card_erase_of_mem h00, Finset.card_product, Finset.card_range]
  have hcnt : ((ecdfPosModesFinset N N h h).filter
      (· < ecdfNeumannModeEig N N h h k 0)).card < M := by
    have h1 := Finset.card_le_card hsub
    have h2 : (S.image fun ab ↦
        if ha : ab.1 < N then if hb : ab.2 < N then
          ecdfNeumannModeEig N N h h ⟨ab.1, ha⟩ ⟨ab.2, hb⟩ else 0 else 0).card ≤ S.card :=
      Finset.card_image_le
    have hkk : 0 < k.1 * k.1 := Nat.mul_pos hk hk
    have hsq : k.1 ^ 2 = k.1 * k.1 := sq k.1
    omega
  exact mem_ecdfRetainedModesFinset_of_count_lt hmem_pos hcnt

/-- On a square `N × N` grid with `3 ≤ N`, `h ≠ 0`, and `2 ≤ M`, the mode `(1, 1)` belongs to
the retained modal set `\Lambda_h^M` (since only the degenerate single value `μ_{1,0} = μ_{0,1}`
lies strictly below `μ_{1,1}`). -/
theorem ecdfNeumannModeEig_sq_one_one_mem_retained {N M : ℕ} (hN : 3 ≤ N) {h : ℝ} (hh : h ≠ 0)
    (hM : 2 ≤ M) :
    ecdfNeumannModeEig N N h h ⟨1, by omega⟩ ⟨1, by omega⟩ ∈
      ecdfRetainedModesFinset N N M h h := by
  have : NeZero N := ⟨by omega⟩
  set k1 : Fin N := ⟨1, by omega⟩
  set k2 : Fin N := ⟨2, by omega⟩
  have hpos : 0 < ecdfNeumannModeEig N N h h k1 k1 :=
    ecdfNeumannModeEig_sq_pos hh (Or.inl one_ne_zero)
  have hmem_pos : ecdfNeumannModeEig N N h h k1 k1 ∈ ecdfPosModesFinset N N h h :=
    mem_ecdfPosModesFinset_iff.mpr ⟨⟨k1, k1, rfl⟩, hpos⟩
  have hh2 : 0 < h ^ (-2 : ℤ) := by
    rw [_root_.zpow_neg]; exact inv_pos.mpr (sq_pos_of_ne_zero (by simpa using hh))
  have hdouble : 2 * Matrix.neumannLaplacian1DEig N k1 < Matrix.neumannLaplacian1DEig N k2 := by
    rw [Matrix.neumannLaplacian1DEig_def, Matrix.neumannLaplacian1DEig_def]
    set θ : ℝ := Real.pi / (2 * (N : ℝ))
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hθ1 : ((k1.1 : ℝ) * Real.pi / (2 * (N : ℝ))) = θ := by
      simp [k1, θ]
    have hθ2 : ((k2.1 : ℝ) * Real.pi / (2 * (N : ℝ))) = 2 * θ := by
      simp only [k2]; push_cast; ring
    have hcos_ge : Real.cos (Real.pi / 6) ≤ Real.cos θ := by
      refine Real.cos_le_cos_of_nonneg_of_le_pi (by dsimp [θ]; positivity)
        (by linarith [Real.pi_pos]) ?_
      dsimp [θ]
      have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    rw [Real.cos_pi_div_six] at hcos_ge
    have hsq_cos : (3 : ℝ) / 4 ≤ Real.cos θ ^ 2 := by
      have hnn : 0 ≤ Real.sqrt 3 / 2 := by positivity
      have hsq := sq_le_sq' (by linarith) hcos_ge
      rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
      linarith
    have hsin_pos : 0 < Real.sin θ ^ 2 := by
      have h1pos : 0 < Matrix.neumannLaplacian1DEig N k1 :=
        Matrix.neumannLaplacian1DEig_pos_of_ne_zero (Fin.ne_of_val_ne (by simp [k1]))
      rw [Matrix.neumannLaplacian1DEig_def, hθ1] at h1pos
      linarith
    rw [hθ1, hθ2, Real.sin_two_mul]
    have hid : 4 * (2 * Real.sin θ * Real.cos θ) ^ 2 =
        4 * Real.cos θ ^ 2 * (4 * Real.sin θ ^ 2) := by ring
    rw [hid]
    nlinarith
  have hsub : (ecdfPosModesFinset N N h h).filter (· < ecdfNeumannModeEig N N h h k1 k1) ⊆
      {ecdfNeumannModeEig N N h h k1 0} := by
    intro μ hμ
    rw [Finset.mem_filter, mem_ecdfPosModesFinset_iff] at hμ
    rcases hμ with ⟨⟨⟨i, j, hij⟩, hμpos⟩, hμlt⟩
    rw [← hij, ecdfNeumannModeEig_def, ecdfNeumannModeEig_def] at hμlt
    have hi_le : Matrix.neumannLaplacian1DEig N i ≤ 2 * Matrix.neumannLaplacian1DEig N k1 := by
      have hj_nn : 0 ≤ h ^ (-2 : ℤ) * Matrix.neumannLaplacian1DEig N j :=
        mul_nonneg hh2.le (Matrix.neumannLaplacian1DEig_nonneg N j)
      have hmul : h ^ (-2 : ℤ) * Matrix.neumannLaplacian1DEig N i <
          h ^ (-2 : ℤ) * (2 * Matrix.neumannLaplacian1DEig N k1) := by linarith
      exact ((mul_lt_mul_iff_right₀ hh2).mp hmul).le
    have hj_le : Matrix.neumannLaplacian1DEig N j ≤ 2 * Matrix.neumannLaplacian1DEig N k1 := by
      have hi_nn : 0 ≤ h ^ (-2 : ℤ) * Matrix.neumannLaplacian1DEig N i :=
        mul_nonneg hh2.le (Matrix.neumannLaplacian1DEig_nonneg N i)
      have hmul : h ^ (-2 : ℤ) * Matrix.neumannLaplacian1DEig N j <
          h ^ (-2 : ℤ) * (2 * Matrix.neumannLaplacian1DEig N k1) := by linarith
      exact ((mul_lt_mul_iff_right₀ hh2).mp hmul).le
    have hik2 : i.1 < 2 := by
      have hlt : Matrix.neumannLaplacian1DEig N i < Matrix.neumannLaplacian1DEig N k2 :=
        lt_of_le_of_lt hi_le hdouble
      exact (Matrix.strictMono_neumannLaplacian1DEig N).lt_iff_lt.mp hlt
    have hjk2 : j.1 < 2 := by
      have hlt : Matrix.neumannLaplacian1DEig N j < Matrix.neumannLaplacian1DEig N k2 :=
        lt_of_le_of_lt hj_le hdouble
      exact (Matrix.strictMono_neumannLaplacian1DEig N).lt_iff_lt.mp hlt
    rw [Finset.mem_singleton, ← hij]
    have hi01 : i.1 = 0 ∨ i.1 = 1 := by omega
    have hj01 : j.1 = 0 ∨ j.1 = 1 := by omega
    rcases hi01 with hi0 | hi1 <;> rcases hj01 with hj0 | hj1
    · exfalso
      have hi0' : i = 0 := Fin.ext hi0
      have hj0' : j = 0 := Fin.ext hj0
      rw [← hij, hi0', hj0', ecdfNeumannModeEig_def, Matrix.neumannLaplacian1DEig_zero,
        mul_zero, add_zero] at hμpos
      exact lt_irrefl 0 hμpos
    · have hi0' : i = 0 := Fin.ext hi0
      have hj1' : j = k1 := Fin.ext hj1
      rw [hi0', hj1', ecdfNeumannModeEig_def, ecdfNeumannModeEig_def,
        Matrix.neumannLaplacian1DEig_zero]
      ring
    · have hi1' : i = k1 := Fin.ext hi1
      have hj0' : j = 0 := Fin.ext hj0
      rw [hi1', hj0']
    · exfalso
      have hi1' : i = k1 := Fin.ext hi1
      have hj1' : j = k1 := Fin.ext hj1
      rw [hi1', hj1'] at hμlt
      exact lt_irrefl _ hμlt
  have hcnt : ((ecdfPosModesFinset N N h h).filter
      (· < ecdfNeumannModeEig N N h h k1 k1)).card < M :=
    lt_of_le_of_lt (le_trans (Finset.card_le_card hsub) (by simp)) hM
  exact mem_ecdfRetainedModesFinset_of_count_lt hmem_pos hcnt

/-- Retained continuous Turing mode band
`\mathcal T_h^M = \{\mu \in \Lambda_h^M : h(\mu) < 0\}`. -/
def ecdfRetainedTuringFinset (Nx Ny M : ℕ) (hₓ hᵧ Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) : Finset ℝ :=
  (ecdfRetainedModesFinset Nx Ny M hₓ hᵧ).filter
    (fun μ ↦ turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ < 0)

/-- Retained Turing band `\mathcal T_h^M` viewed as a `Set ℝ`. -/
def ecdfRetainedTuringModes (Nx Ny M : ℕ) (hₓ hᵧ Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) : Set ℝ :=
  ↑(ecdfRetainedTuringFinset Nx Ny M hₓ hᵧ Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ)

/-- Definitional unfolding of `ecdfRetainedTuringFinset`. -/
theorem ecdfRetainedTuringFinset_def (Nx Ny M : ℕ) (hₓ hᵧ Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    ecdfRetainedTuringFinset Nx Ny M hₓ hᵧ Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ =
      (ecdfRetainedModesFinset Nx Ny M hₓ hᵧ).filter
        (fun μ ↦ turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ < 0) := rfl

/-- Definitional unfolding of `ecdfRetainedTuringModes`. -/
theorem ecdfRetainedTuringModes_def (Nx Ny M : ℕ) (hₓ hᵧ Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    ecdfRetainedTuringModes Nx Ny M hₓ hᵧ Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ =
      ↑(ecdfRetainedTuringFinset Nx Ny M hₓ hᵧ Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ) := rfl

@[simp, grind =] theorem mem_ecdfRetainedTuringFinset_iff {Nx Ny M : ℕ}
    {hₓ hᵧ Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ} :
    μ ∈ ecdfRetainedTuringFinset Nx Ny M hₓ hᵧ Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ ↔
      μ ∈ ecdfRetainedModesFinset Nx Ny M hₓ hᵧ ∧ turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ < 0 := by
  simp [ecdfRetainedTuringFinset]

theorem mem_ecdfRetainedTuringModes_iff {Nx Ny M : ℕ}
    {hₓ hᵧ Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ} :
    μ ∈ ecdfRetainedTuringModes Nx Ny M hₓ hᵧ Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ ↔
      μ ∈ ecdfRetainedModesFinset Nx Ny M hₓ hᵧ ∧ turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ < 0 :=
  mem_ecdfRetainedTuringFinset_iff

/-! ### 2. `EX-S` Generalized Polynomial Equivalence, Criterion, Maps, and Margins -/

theorem exGenPoly_pe_eq (σ h_t fᵤ fᵥ gᵤ gᵥ r x : ℝ) :
    exGenPoly .pe σ h_t fᵤ fᵥ gᵤ gᵥ r x = exGenPoly .se σ h_t fᵤ fᵥ gᵤ gᵥ r x := rfl

theorem exGenPoly_ape_eq (σ h_t fᵤ fᵥ gᵤ gᵥ r x : ℝ) :
    exGenPoly .ape σ h_t fᵤ fᵥ gᵤ gᵥ r x = exGenPoly .ase σ h_t fᵤ fᵥ gᵤ gᵥ r x := rfl

theorem exGenPoly_evpe_eq (σ h_t fᵤ fᵥ gᵤ gᵥ r x : ℝ) :
    exGenPoly .evpe σ h_t fᵤ fᵥ gᵤ gᵥ r x = exGenPoly .evse σ h_t fᵤ fᵥ gᵤ gᵥ r x := rfl

theorem exGenPoly_evape_eq (σ h_t fᵤ fᵥ gᵤ gᵥ r x : ℝ) :
    exGenPoly .evape σ h_t fᵤ fᵥ gᵤ gᵥ r x = exGenPoly .evase σ h_t fᵤ fᵥ gᵤ gᵥ r x := rfl

/-- Fixed-mesh fully discrete Turing instability criterion `\eqref{eq:D_EX_modal_section7}` for
`EX-S`: `0 < h_t`, kinetic stability, nondegenerate implicit reaction denominators,
homogeneous-mode stability, and `J₁ < 0 ∨ J₂ < 0` at some retained mode `μ ∈ \Lambda_h^M`. -/
def exModalCriterion (Nx Ny M : ℕ) (hₓ hᵧ : ℝ) (s : ReactionScheme)
    (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) : Prop :=
  (0 < h_t ∧ IsKineticStable fᵤ fᵥ gᵤ gᵥ ∧
      (s.reactionClass = .se → 1 - h_t * fᵤ ≠ 0) ∧
      (s.reactionClass = .ase → 1 - h_t * gᵥ ≠ 0) ∧
      IsStableOnMode (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ)) ∧
    ∃ μ ∈ ecdfRetainedModesFinset Nx Ny M hₓ hᵧ,
      juryOne (modalAmpMatrix .ex s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) < 0 ∨
        juryTwo (modalAmpMatrix .ex s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) < 0

/-- Definitional unfolding of `exModalCriterion`. -/
theorem exModalCriterion_def (Nx Ny M : ℕ) (hₓ hᵧ : ℝ) (s : ReactionScheme)
    (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    exModalCriterion Nx Ny M hₓ hᵧ s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ =
      ((0 < h_t ∧ IsKineticStable fᵤ fᵥ gᵤ gᵥ ∧
          (s.reactionClass = .se → 1 - h_t * fᵤ ≠ 0) ∧
          (s.reactionClass = .ase → 1 - h_t * gᵥ ≠ 0) ∧
          IsStableOnMode (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ)) ∧
        ∃ μ ∈ ecdfRetainedModesFinset Nx Ny M hₓ hᵧ,
          juryOne (modalAmpMatrix .ex s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) < 0 ∨
            juryTwo (modalAmpMatrix .ex s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) < 0) := rfl

/-- Equivalence of `exModalCriterion` with `HasDiscreteTuringInstabilityOn` over
`ecdfRetainedModes` under kinetic stability and implicit-step nondegeneracy
(`0 < h_t`, `0 ≤ Dᵤ`, `0 ≤ Dᵥ`). -/
theorem exModalCriterion_iff_hasDiscreteTuringInstabilityOn (Nx Ny M : ℕ) (hₓ hᵧ : ℝ)
    (s : ReactionScheme) {h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ} (hh : 0 < h_t) (hDu : 0 ≤ Dᵤ)
    (hDv : 0 ≤ Dᵥ) (hkin : IsKineticStable fᵤ fᵥ gᵤ gᵥ)
    (hsf : s.reactionClass = .se → 1 - h_t * fᵤ ≠ 0)
    (hsg : s.reactionClass = .ase → 1 - h_t * gᵥ ≠ 0) :
    exModalCriterion Nx Ny M hₓ hᵧ s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ ↔
      HasDiscreteTuringInstabilityOn (ecdfRetainedModes Nx Ny M hₓ hᵧ)
        (modalAmpMatrix .ex s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ) := by
  rw [exModalCriterion_def, hasDiscreteTuringInstabilityOn_iff_jury,
    modalAmpMatrix_zero_eq_reactionJacobian, isStableOnMode_iff_jury]
  constructor
  · rintro ⟨⟨_, _, _, _, hstab⟩, μ, hμ, hbad⟩
    refine ⟨hstab, μ, hμ, pos_of_mem_ecdfRetainedModesFinset hμ, ?_⟩
    rcases hbad with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · rintro ⟨hstab, μ, hμ, hμpos, (h1 | h2 | h3)⟩
    · exact ⟨⟨hh, hkin, hsf, hsg, hstab⟩, μ, hμ, Or.inl h1⟩
    · exact ⟨⟨hh, hkin, hsf, hsg, hstab⟩, μ, hμ, Or.inr h2⟩
    · exfalso
      have hpos3 := prop_J3_monotonicity .ex s hh.le hDu hDv hμpos.le hstab.2.2
      linarith

/-- Equivalence of `exModalCriterion` with negative sign of `exGenPoly` (`F₁^S` or `F₂^S`) on some
retained mode `μ ∈ \Lambda_h^M` (`Dᵤ ≠ 0`). -/
theorem exModalCriterion_iff_exists_exGenPoly_neg (Nx Ny M : ℕ) (hₓ hᵧ : ℝ)
    (s : ReactionScheme) (h_t : ℝ) {Dᵤ : ℝ} (hDu : Dᵤ ≠ 0) (Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    exModalCriterion Nx Ny M hₓ hᵧ s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ ↔
      (0 < h_t ∧ IsKineticStable fᵤ fᵥ gᵤ gᵥ ∧
          (s.reactionClass = .se → 1 - h_t * fᵤ ≠ 0) ∧
          (s.reactionClass = .ase → 1 - h_t * gᵥ ≠ 0) ∧
          IsStableOnMode (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ)) ∧
        ∃ μ ∈ ecdfRetainedModesFinset Nx Ny M hₓ hᵧ,
          exGenPoly s (-1) h_t fᵤ fᵥ gᵤ gᵥ (Dᵥ / Dᵤ) (Real.exp (-h_t * Dᵤ * μ)) < 0 ∨
            exGenPoly s 1 h_t fᵤ fᵥ gᵤ gᵥ (Dᵥ / Dᵤ) (Real.exp (-h_t * Dᵤ * μ)) < 0 := by
  rw [exModalCriterion_def]
  apply and_congr_right
  intro _
  refine exists_congr fun μ ↦ and_congr_right fun _ ↦ ?_
  rw [juryOne_ex_eq_exGenPoly s hDu, juryTwo_ex_eq_exGenPoly s hDu]

/-- Fixed-mesh `EX-S` Turing instability region `\mathcal D_{h,M}^{EX-\mathcal S}(h_t)`
(`\eqref{eq:D_EX_modal_section7}`) in the `(a, b)` Gierer–Meinhardt parameter plane. -/
def gmEXModalTuringRegion (Nx Ny M : ℕ) (hₓ hᵧ : ℝ) (s : ReactionScheme)
    (Dᵤ Dᵥ γ c h_t : ℝ) : Set (ℝ × ℝ) :=
  {ab | let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab);
    exModalCriterion Nx Ny M hₓ hᵧ s h_t Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1)}

/-- Definitional unfolding of `gmEXModalTuringRegion`. -/
theorem gmEXModalTuringRegion_def (Nx Ny M : ℕ) (hₓ hᵧ : ℝ) (s : ReactionScheme)
    (Dᵤ Dᵥ γ c h_t : ℝ) :
    gmEXModalTuringRegion Nx Ny M hₓ hᵧ s Dᵤ Dᵥ γ c h_t =
      {ab | let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab);
        exModalCriterion Nx Ny M hₓ hᵧ s h_t Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1)} := rfl

@[simp, grind =] theorem mem_gmEXModalTuringRegion_iff {Nx Ny M : ℕ} {hₓ hᵧ : ℝ}
    {s : ReactionScheme} {Dᵤ Dᵥ γ c h_t : ℝ} {ab : ℝ × ℝ} :
    ab ∈ gmEXModalTuringRegion Nx Ny M hₓ hᵧ s Dᵤ Dᵥ γ c h_t ↔
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      exModalCriterion Nx Ny M hₓ hᵧ s h_t Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1) := Iff.rfl

/-- Parameter-plane characterization of `gmEXModalTuringRegion` via
`HasDiscreteTuringInstabilityOn` on `ecdfRetainedModes` under kinetic stability and implicit-pole
nondegeneracy. -/
theorem mem_gmEXModalTuringRegion_iff_discreteTuring (Nx Ny M : ℕ) (hₓ hᵧ : ℝ)
    (s : ReactionScheme) {Dᵤ Dᵥ γ c h_t : ℝ} (hh : 0 < h_t) (hDu : 0 ≤ Dᵤ) (hDv : 0 ≤ Dᵥ)
    (ab : ℝ × ℝ)
    (hkin : let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      IsKineticStable (J 0 0) (J 0 1) (J 1 0) (J 1 1))
    (hsf : let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      s.reactionClass = .se → 1 - h_t * J 0 0 ≠ 0)
    (hsg : let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      s.reactionClass = .ase → 1 - h_t * J 1 1 ≠ 0) :
    ab ∈ gmEXModalTuringRegion Nx Ny M hₓ hᵧ s Dᵤ Dᵥ γ c h_t ↔
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      HasDiscreteTuringInstabilityOn (ecdfRetainedModes Nx Ny M hₓ hᵧ)
        (modalAmpMatrix .ex s h_t Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1)) :=
  exModalCriterion_iff_hasDiscreteTuringInstabilityOn Nx Ny M hₓ hᵧ s hh hDu hDv hkin hsf hsg

/-- Five-colour region-map classification for fixed-mesh `EX-S` diagnostics. -/
def gmEXRegionColour (Nx Ny M : ℕ) (hₓ hᵧ : ℝ) (s : ReactionScheme)
    (Dᵤ Dᵥ γ c h_t : ℝ) (ab : ℝ × ℝ) : RegionColour :=
  let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
  classifyRegionColour
    (0 < h_t ∧ IsKineticStable (J 0 0) (J 0 1) (J 1 0) (J 1 1) ∧
      (s.reactionClass = .se → 1 - h_t * J 0 0 ≠ 0) ∧
      (s.reactionClass = .ase → 1 - h_t * J 1 1 ≠ 0) ∧
      IsStableOnMode (reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1)))
    (ab ∈ gmContTuringRegion Dᵤ Dᵥ γ c)
    (ab ∈ gmEXModalTuringRegion Nx Ny M hₓ hᵧ s Dᵤ Dᵥ γ c h_t)

/-- Definitional unfolding of `gmEXRegionColour`. -/
theorem gmEXRegionColour_def (Nx Ny M : ℕ) (hₓ hᵧ : ℝ) (s : ReactionScheme)
    (Dᵤ Dᵥ γ c h_t : ℝ) (ab : ℝ × ℝ) :
    gmEXRegionColour Nx Ny M hₓ hᵧ s Dᵤ Dᵥ γ c h_t ab =
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      classifyRegionColour
        (0 < h_t ∧ IsKineticStable (J 0 0) (J 0 1) (J 1 0) (J 1 1) ∧
          (s.reactionClass = .se → 1 - h_t * J 0 0 ≠ 0) ∧
          (s.reactionClass = .ase → 1 - h_t * J 1 1 ≠ 0) ∧
          IsStableOnMode (reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1)))
        (ab ∈ gmContTuringRegion Dᵤ Dᵥ γ c)
        (ab ∈ gmEXModalTuringRegion Nx Ny M hₓ hᵧ s Dᵤ Dᵥ γ c h_t) := rfl

/-- Minimum of a real-valued modal diagnostic `f` over a finite mode set `K`, guarded by `0` when
`K` is empty. -/
def exModalMargin (K : Finset ℝ) (f : ℝ → ℝ) : ℝ :=
  if h : K.Nonempty then (K.image f).min' (h.image f) else 0

/-- Exact evaluation of `exModalMargin` when `K.Nonempty`. -/
theorem exModalMargin_eq_min' {K : Finset ℝ} (hK : K.Nonempty) (f : ℝ → ℝ) :
    exModalMargin K f = (K.image f).min' (hK.image f) := by
  simp [exModalMargin, hK]

/-- Guard value `0` of `exModalMargin` on an empty mode set. -/
@[simp, grind =] theorem exModalMargin_empty (f : ℝ → ℝ) : exModalMargin ∅ f = 0 := by
  simp [exModalMargin]

/-- Every mode `μ ∈ K` bounds `exModalMargin K f` from above. -/
theorem exModalMargin_le {K : Finset ℝ} {f : ℝ → ℝ} {μ : ℝ} (hμ : μ ∈ K) :
    exModalMargin K f ≤ f μ := by
  have hK : K.Nonempty := ⟨μ, hμ⟩
  rw [exModalMargin_eq_min' hK f]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem f hμ)

/-- Lower bound characterization for `exModalMargin K f` when `K.Nonempty`. -/
theorem le_exModalMargin_of_forall {K : Finset ℝ} (hK : K.Nonempty) {f : ℝ → ℝ} {c : ℝ}
    (hc : ∀ μ ∈ K, c ≤ f μ) : c ≤ exModalMargin K f := by
  rw [exModalMargin_eq_min' hK f]
  refine (Finset.le_min'_iff _ _).mpr fun y hy ↦ ?_
  rcases Finset.mem_image.mp hy with ⟨μ, hμ, rfl⟩
  exact hc μ hμ

/-- Negativity characterization `exModalMargin K f < 0 ↔ ∃ μ ∈ K, f μ < 0` when `K.Nonempty`. -/
theorem exModalMargin_lt_zero_iff {K : Finset ℝ} (hK : K.Nonempty) (f : ℝ → ℝ) :
    exModalMargin K f < 0 ↔ ∃ μ ∈ K, f μ < 0 := by
  rw [exModalMargin_eq_min' hK f]
  constructor
  · intro hlt
    have hmem := Finset.min'_mem (K.image f) (hK.image f)
    rcases Finset.mem_image.mp hmem with ⟨μ, hμ, hfeq⟩
    exact ⟨μ, hμ, hfeq ▸ hlt⟩
  · rintro ⟨μ, hμ, hlt⟩
    exact lt_of_le_of_lt (Finset.min'_le _ _ (Finset.mem_image_of_mem f hμ)) hlt

/-- Positivity characterization `0 < exModalMargin K f ↔ ∀ μ ∈ K, 0 < f μ` when `K.Nonempty`. -/
theorem zero_lt_exModalMargin_iff {K : Finset ℝ} (hK : K.Nonempty) (f : ℝ → ℝ) :
    0 < exModalMargin K f ↔ ∀ μ ∈ K, 0 < f μ := by
  rw [exModalMargin_eq_min' hK f, Finset.lt_min'_iff]
  simp only [Finset.mem_image]
  constructor
  · intro h μ hμ; exact h _ ⟨μ, hμ, rfl⟩
  · rintro h _ ⟨μ, hμ, rfl⟩; exact h μ hμ

/-- All-mode first `EX-S` margin `m_{1,all}^{EX-S}(h_t) = \min_{\mu \in \Lambda_h^M} F_1^S(x_\mu)`
(`\eqref{eq:EX_margins_example1}`). -/
def exMarginOneAll (Nx Ny M : ℕ) (hₓ hᵧ : ℝ) (s : ReactionScheme)
    (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) : ℝ :=
  exModalMargin (ecdfRetainedModesFinset Nx Ny M hₓ hᵧ)
    fun μ ↦ exGenPoly s (-1) h_t fᵤ fᵥ gᵤ gᵥ (Dᵥ / Dᵤ) (Real.exp (-h_t * Dᵤ * μ))

/-- Turing-band first `EX-S` margin
`m_{1,T}^{EX-S}(h_t) = \min_{\mu \in \mathcal T_h^M} F_1^S(x_\mu)`
(`\eqref{eq:EX_margins_example2}`). -/
def exMarginOneTuring (Nx Ny M : ℕ) (hₓ hᵧ : ℝ) (s : ReactionScheme)
    (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) : ℝ :=
  exModalMargin (ecdfRetainedTuringFinset Nx Ny M hₓ hᵧ Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ)
    fun μ ↦ exGenPoly s (-1) h_t fᵤ fᵥ gᵤ gᵥ (Dᵥ / Dᵤ) (Real.exp (-h_t * Dᵤ * μ))

/-- All-mode second `EX-S` margin `m_2^{EX-S}(h_t) = \min_{\mu \in \Lambda_h^M} F_2^S(x_\mu)`
(`\eqref{eq:EX_margins_example1}`–`\eqref{eq:EX_margins_example2}`). -/
def exMarginTwo (Nx Ny M : ℕ) (hₓ hᵧ : ℝ) (s : ReactionScheme)
    (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) : ℝ :=
  exModalMargin (ecdfRetainedModesFinset Nx Ny M hₓ hᵧ)
    fun μ ↦ exGenPoly s 1 h_t fᵤ fᵥ gᵤ gᵥ (Dᵥ / Dᵤ) (Real.exp (-h_t * Dᵤ * μ))

/-- Equivalence of `exModalCriterion` with negative `exMarginOneAll` or `exMarginTwo` when
`Dᵤ ≠ 0` and `(ecdfRetainedModesFinset ...).Nonempty`. -/
theorem exModalCriterion_iff_exMargin_lt_zero (Nx Ny M : ℕ) (hₓ hᵧ : ℝ)
    (s : ReactionScheme) (h_t : ℝ) {Dᵤ : ℝ} (hDu : Dᵤ ≠ 0) (Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ)
    (hne : (ecdfRetainedModesFinset Nx Ny M hₓ hᵧ).Nonempty) :
    exModalCriterion Nx Ny M hₓ hᵧ s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ ↔
      (0 < h_t ∧ IsKineticStable fᵤ fᵥ gᵤ gᵥ ∧
          (s.reactionClass = .se → 1 - h_t * fᵤ ≠ 0) ∧
          (s.reactionClass = .ase → 1 - h_t * gᵥ ≠ 0) ∧
          IsStableOnMode (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ)) ∧
        (exMarginOneAll Nx Ny M hₓ hᵧ s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ < 0 ∨
          exMarginTwo Nx Ny M hₓ hᵧ s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ < 0) := by
  rw [exModalCriterion_iff_exists_exGenPoly_neg Nx Ny M hₓ hᵧ s h_t hDu]
  apply and_congr_right
  intro _
  rw [exMarginOneAll, exMarginTwo, exModalMargin_lt_zero_iff hne, exModalMargin_lt_zero_iff hne]
  exact ⟨fun ⟨μ, hμ, h⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨μ, hμ, h1⟩) (fun h2 ↦ Or.inr ⟨μ, hμ, h2⟩),
    fun h ↦ h.elim (fun ⟨μ, hμ, h1⟩ ↦ ⟨μ, hμ, Or.inl h1⟩)
      (fun ⟨μ, hμ, h2⟩ ↦ ⟨μ, hμ, Or.inr h2⟩)⟩

/-! ### 3. Small-`h_t` Recovery on Retained Modal Sets -/

private lemma eventually_Ioo_nhdsGT_ex {T : ℝ} (hT : 0 < T) :
    ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), h_t ∈ Set.Ioo 0 T := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hT] with h hh hpos
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos] at hh
  exact ⟨hpos, hh⟩

private lemma juryOne_eventually_lt_zero_of_turingPoly_neg (s : ReactionScheme)
    {Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ} (hpoly : turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ < 0) :
    ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ),
      juryOne (modalAmpMatrix .ex s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) < 0 := by
  have hbigO := (Asymptotics.isBigO_iff).mp
    (juryOne_continuous_interpretation .ex s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ)
  obtain ⟨C, hC⟩ := hbigO
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hC
  have hm_pos : 0 < min δ ((-turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) / (max C 0 + 1)) :=
    lt_min hδpos (div_pos (by linarith) (by linarith [le_max_right C 0]))
  filter_upwards [eventually_Ioo_nhdsGT_ex hm_pos] with h_t hh
  have hdist : dist h_t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh.1]
    exact lt_of_lt_of_le hh.2 (min_le_left _ _)
  have hbd := hδ hdist
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hh.1 3)] at hbd
  have hupper := (abs_le.mp hbd).2
  have hlt_poly : C * h_t < -turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ := by
    have hC_le : C ≤ max C 0 + 1 := by linarith [le_max_left C 0]
    have hh2 : h_t < (-turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) / (max C 0 + 1) :=
      lt_of_lt_of_le hh.2 (min_le_right _ _)
    have hmul : h_t * (max C 0 + 1) < -turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ :=
      (lt_div_iff₀ (by linarith [le_max_right C 0])).mp hh2
    nlinarith [mul_le_mul_of_nonneg_right hC_le hh.1.le]
  have hsq : 0 < h_t ^ 2 := sq_pos_of_pos hh.1
  have hid : juryOne (modalAmpMatrix .ex s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) ≤
      h_t ^ 2 * (turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ + C * h_t) := by
    linarith [show C * h_t ^ 3 = h_t ^ 2 * (C * h_t) by ring]
  exact lt_of_le_of_lt hid (mul_neg_of_pos_of_neg hsq (by linarith))

private lemma juryOne_eventually_pos_of_turingPoly_pos (s : ReactionScheme)
    {Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ} (hpoly : 0 < turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) :
    ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ),
      0 < juryOne (modalAmpMatrix .ex s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) := by
  have hbigO := (Asymptotics.isBigO_iff).mp
    (juryOne_continuous_interpretation .ex s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ)
  obtain ⟨C, hC⟩ := hbigO
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hC
  have hm_pos : 0 < min δ (turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ / (max C 0 + 1)) :=
    lt_min hδpos (div_pos hpoly (by linarith [le_max_right C 0]))
  filter_upwards [eventually_Ioo_nhdsGT_ex hm_pos] with h_t hh
  have hdist : dist h_t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh.1]
    exact lt_of_lt_of_le hh.2 (min_le_left _ _)
  have hbd := hδ hdist
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hh.1 3)] at hbd
  have hlower := (abs_le.mp hbd).1
  have hlt_poly : C * h_t < turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ := by
    have hC_le : C ≤ max C 0 + 1 := by linarith [le_max_left C 0]
    have hh2 : h_t < turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ / (max C 0 + 1) :=
      lt_of_lt_of_le hh.2 (min_le_right _ _)
    have hmul : h_t * (max C 0 + 1) < turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ :=
      (lt_div_iff₀ (by linarith [le_max_right C 0])).mp hh2
    nlinarith [mul_le_mul_of_nonneg_right hC_le hh.1.le]
  have hsq : 0 < h_t ^ 2 := sq_pos_of_pos hh.1
  have hid : h_t ^ 2 * (turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ - C * h_t) ≤
      juryOne (modalAmpMatrix .ex s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) := by
    linarith [show C * h_t ^ 3 = h_t ^ 2 * (C * h_t) by ring]
  exact lt_of_lt_of_le (mul_pos hsq (by linarith)) hid

private lemma juryTwo_eventually_pos_nhdsGT (s : ReactionScheme) (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ),
      0 < juryTwo (modalAmpMatrix .ex s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) := by
  have hbigO := (Asymptotics.isBigO_iff).mp
    (juryTwo_continuous_interpretation_order_two .ex s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ)
  obtain ⟨C, hC⟩ := hbigO
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hC
  let T : ℝ := (contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ).trace
  have hmin : 0 < min (min δ 1) (1 / (2 * |T| + max C 0 + 1)) :=
    lt_min (lt_min hδpos zero_lt_one) (by positivity)
  filter_upwards [eventually_Ioo_nhdsGT_ex hmin] with h_t hh
  have hlt1 : h_t < 1 := lt_of_lt_of_le hh.2 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hdist : dist h_t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh.1]
    exact lt_of_lt_of_le hh.2 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hbd := hδ hdist
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hh.1)] at hbd
  have hlower := (abs_le.mp hbd).1
  have hsq_le : h_t ^ 2 ≤ h_t := by
    rw [sq]; exact mul_le_of_le_one_left hh.1.le hlt1.le
  have hC_le : C ≤ max C 0 + 1 := by linarith [le_max_left C 0]
  have hC_nn : 0 ≤ max C 0 + 1 := by positivity
  have h2T : 0 < 2 * |T| + max C 0 + 1 := by positivity
  have hmul : h_t * (2 * |T| + max C 0 + 1) < 1 :=
    (lt_div_iff₀ h2T).mp (lt_of_lt_of_le hh.2 (min_le_right _ _))
  have h1 : -((max C 0 + 1) * h_t) ≤ -(C * h_t ^ 2) := by
    have ha : C * h_t ^ 2 ≤ (max C 0 + 1) * h_t ^ 2 :=
      mul_le_mul_of_nonneg_right hC_le (sq_nonneg h_t)
    have hb : (max C 0 + 1) * h_t ^ 2 ≤ (max C 0 + 1) * h_t :=
      mul_le_mul_of_nonneg_left hsq_le hC_nn
    linarith
  have h2 : -(2 * |T| * h_t) ≤ 2 * h_t * T := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le T) (by linarith [hh.1] : 0 ≤ 2 * h_t)
    linarith
  linarith

private lemma eventually_one_sub_mul_ne_zero_ex (a : ℝ) :
    ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), 1 - h_t * a ≠ 0 := by
  have hcont : ContinuousAt (fun h_t : ℝ ↦ 1 - h_t * a) 0 := by fun_prop
  have hev : ∀ᶠ h_t : ℝ in 𝓝 (0 : ℝ), 0 < 1 - h_t * a :=
    hcont.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 - 0 * a))
  exact (hev.filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ h.ne'

/-- Whenever kinetic stability holds and some retained mode `μ ∈ \Lambda_h^M` is continuously
Turing unstable (`h(μ) < 0`), every `EX-S` scheme satisfies `exModalCriterion` for all
sufficiently small `h_t > 0`. -/
theorem exModalCriterion_eventually_of_mode_turing (Nx Ny M : ℕ) (hₓ hᵧ : ℝ)
    (s : ReactionScheme) {Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ} (hkin : IsKineticStable fᵤ fᵥ gᵤ gᵥ)
    (hmode : ∃ μ ∈ ecdfRetainedModesFinset Nx Ny M hₓ hᵧ,
      turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ < 0) :
    ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), exModalCriterion Nx Ny M hₓ hᵧ s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ := by
  obtain ⟨μ, hμ, hpoly⟩ := hmode
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_isStableOnMode_reactionJacobian s hkin,
    eventually_one_sub_mul_ne_zero_ex fᵤ,
    eventually_one_sub_mul_ne_zero_ex gᵥ,
    juryOne_eventually_lt_zero_of_turingPoly_neg s hpoly]
    with h_t hh hstab hsf hsg hJ1
  exact ⟨⟨hh, hkin, fun _ ↦ hsf, fun _ ↦ hsg, hstab⟩, μ, hμ, Or.inl hJ1⟩

/-- Every parameter point in `gmContTuringRegion` possessing a retained continuous Turing mode
`μ ∈ \Lambda_h^M` is eventually classified as `.green` by every `EX-S` scheme as `h_t → 0+`. -/
theorem gmEXRegionColour_eventually_green_of_mode_turing (Nx Ny M : ℕ) (hₓ hᵧ : ℝ)
    (s : ReactionScheme) {Dᵤ Dᵥ γ c : ℝ} {ab : ℝ × ℝ}
    (hab : ab ∈ gmContTuringRegion Dᵤ Dᵥ γ c)
    (hmode : ∃ μ ∈ ecdfRetainedModesFinset Nx Ny M hₓ hᵧ,
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      turingPoly Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1) μ < 0) :
    ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ),
      gmEXRegionColour Nx Ny M hₓ hᵧ s Dᵤ Dᵥ γ c h_t ab = .green := by
  have htur : HasContinuousTuring Dᵤ Dᵥ
      (gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 0 0)
      (gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 0 1)
      (gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 1 0)
      (gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 1 1) := hab
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_isStableOnMode_reactionJacobian s htur.1,
    eventually_one_sub_mul_ne_zero_ex (gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 0 0),
    eventually_one_sub_mul_ne_zero_ex (gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 1 1),
    exModalCriterion_eventually_of_mode_turing Nx Ny M hₓ hᵧ s htur.1 hmode]
    with h_t hh hstab hsf hsg hcrit
  rw [gmEXRegionColour_def, classifyRegionColour_eq_green_iff, mem_gmContTuringRegion_iff,
    mem_gmEXModalTuringRegion_iff]
  exact ⟨⟨hh, htur.1, fun _ ↦ hsf, fun _ ↦ hsg, hstab⟩, htur, hcrit⟩

/-- Whenever every retained mode `μ ∈ \Lambda_h^M` has `h(μ) > 0`, every `EX-S` scheme avoids
discrete non-homogeneous instability on `\Lambda_h^M` for all sufficiently small `h_t > 0`. -/
theorem not_exModalCriterion_eventually_of_forall_turingPoly_pos (Nx Ny M : ℕ) (hₓ hᵧ : ℝ)
    (s : ReactionScheme) {Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ}
    (hall : ∀ μ ∈ ecdfRetainedModesFinset Nx Ny M hₓ hᵧ,
      0 < turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) :
    ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ),
      ¬ exModalCriterion Nx Ny M hₓ hᵧ s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ := by
  have hJ1 : ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ),
      ∀ μ ∈ ecdfRetainedModesFinset Nx Ny M hₓ hᵧ,
        0 < juryOne (modalAmpMatrix .ex s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) :=
    (Filter.eventually_all_finset (ecdfRetainedModesFinset Nx Ny M hₓ hᵧ)).mpr fun μ hμ ↦
      juryOne_eventually_pos_of_turingPoly_pos s (hall μ hμ)
  have hJ2 : ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ),
      ∀ μ ∈ ecdfRetainedModesFinset Nx Ny M hₓ hᵧ,
        0 < juryTwo (modalAmpMatrix .ex s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) :=
    (Filter.eventually_all_finset (ecdfRetainedModesFinset Nx Ny M hₓ hᵧ)).mpr fun μ _ ↦
      juryTwo_eventually_pos_nhdsGT s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ
  filter_upwards [hJ1, hJ2] with h_t hj1 hj2 hcrit
  rcases hcrit with ⟨_, μ, hμ, hbad | hbad⟩
  · exact absurd (hj1 μ hμ) (not_lt.mpr hbad.le)
  · exact absurd (hj2 μ hμ) (not_lt.mpr hbad.le)

/-- Every kinetically stable non-Turing parameter point with `h(μ) > 0` across `\Lambda_h^M` is
eventually classified as `.grey` by every `EX-S` scheme as `h_t → 0+`. -/
theorem gmEXRegionColour_eventually_grey_of_forall_turingPoly_pos (Nx Ny M : ℕ) (hₓ hᵧ : ℝ)
    (s : ReactionScheme) {Dᵤ Dᵥ γ c : ℝ} {ab : ℝ × ℝ}
    (hkin : IsKineticStable
      (gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 0 0)
      (gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 0 1)
      (gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 1 0)
      (gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 1 1))
    (hncont : ¬ ab ∈ gmContTuringRegion Dᵤ Dᵥ γ c)
    (hall : ∀ μ ∈ ecdfRetainedModesFinset Nx Ny M hₓ hᵧ,
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      0 < turingPoly Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1) μ) :
    ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ),
      gmEXRegionColour Nx Ny M hₓ hᵧ s Dᵤ Dᵥ γ c h_t ab = .grey := by
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_isStableOnMode_reactionJacobian s hkin,
    eventually_one_sub_mul_ne_zero_ex (gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 0 0),
    eventually_one_sub_mul_ne_zero_ex (gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 1 1),
    not_exModalCriterion_eventually_of_forall_turingPoly_pos Nx Ny M hₓ hᵧ s hall]
    with h_t hh hstab hsf hsg hncrit
  rw [gmEXRegionColour_def, classifyRegionColour_eq_grey_iff, mem_gmEXModalTuringRegion_iff]
  exact ⟨⟨hh, hkin, fun _ ↦ hsf, fun _ ↦ hsg, hstab⟩, hncont, hncrit⟩

end Papers.arxiv_2606_23211
