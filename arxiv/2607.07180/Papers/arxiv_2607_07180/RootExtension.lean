module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxuan Xiao, "Schanuel Integration and
   Euler Characteristic of Semi-algebraic Sets", arXiv:2607.07180,
   https://arxiv.org/abs/2607.07180. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Papers.arxiv_2607_07180.CAD
public import Papers.arxiv_2607_07180.SchanuelIntegral

import PaperLib.Geometry.RealAlgebraic.OneDim
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Schanuel Integrability of Semialgebraic Indicators and Local Root Extension

Formalization of Section 4 (lines 375--555) of `arXiv:2607.07180`:
- Proposition 4.1 (`prop:semialgebraic-indicator-schanuel-integrable`): every semialgebraic set
  `A ⊆ ℝ^n` has Schanuel-integrable indicator `1_A` with respect to every ordered linear basis
  of `ℝ^n`, together with cell step-integral and `stdIntegral` formulas (`(-1)^d`) for
  `IsSnocCAD` cells.
- Lemma 4.2 (`lem:local-extension-root-function`): local smooth extension of a continuous simple
  root function `ξ : C → ℝ` of a multivariate polynomial `g ∈ ℝ[X_1, …, X_{n+1}]` over a
  connected locally path-connected base `C ⊆ ℝ^n`, together with the implicit partial derivative
  formula.
- Remark 4.3 (`rem:monotone-root-functions`): piecewise monotonicity / constancy of smooth root
  functions on 1D open interval CAD cells adapted to a `∂/∂y`-closed family `L` and
  `∂g_ξ/∂x`.

## Main declarations

- `isStdIntegrable_snocCell`, `stdIntegral_snocCell`,
  `isStdIntegrable_indicator_of_isSemialgebraic`,
  `isIntegrableWrt_indicator_of_isSemialgebraic`.
- `exists_contDiffOn_extend_simple_root`.
- `monotone_root_of_closed_pderiv_one`.

## Source correspondence

`Euler_Characteristic_of_Semi_Algebraic_Sets.tex` (Section 4,
lines 375--553): Proposition 4.1,
Lemma 4.2, and Remark 4.3.

## Formalization Notes

None.
-/

@[expose] public section

open Function MvPolynomial Set Topology
open scoped ContDiff Topology

namespace Papers.arxiv_2607_07180

/-! ### Section 1: Schanuel Integrability of CAD Cells and Semialgebraic Sets (Prop 4.1) -/

section Prop4_1

private lemma stepIntegral_snocGraphCell {k : ℕ} {C : Set (Fin k → ℝ)}
    {ξ : (Fin k → ℝ) → ℝ} :
    (∀ x : Fin k → ℝ, IsIntegrable1D (fun t ↦
      (snocGraphCell C ξ).indicator (fun _ ↦ (1 : ℝ)) (Fin.snoc x t))) ∧
    stepIntegral ((snocGraphCell C ξ).indicator (fun _ ↦ (1 : ℝ))) =
      C.indicator (fun _ ↦ (1 : ℝ)) := by
  classical
  have hfib (x : Fin k → ℝ) :
      (fun t ↦ (snocGraphCell C ξ).indicator (fun _ ↦ (1 : ℝ)) (Fin.snoc x t)) =
        if x ∈ C then ({ξ x} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) else 0 := by
    ext t
    by_cases hx : x ∈ C
    · simp only [hx, ↓reduceIte]
      by_cases ht : t = ξ x
      · have hm : Fin.snoc x t ∈ snocGraphCell C ξ := by
          rw [mem_snocGraphCell, Fin.init_snoc, Fin.snoc_last]; exact ⟨hx, ht⟩
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem ht]
      · have hm : Fin.snoc x t ∉ snocGraphCell C ξ := by
          rw [mem_snocGraphCell, Fin.init_snoc, Fin.snoc_last]; exact fun h ↦ ht h.2
        rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem ht]
    · simp only [hx, ↓reduceIte, Pi.zero_apply]
      have hm : Fin.snoc x t ∉ snocGraphCell C ξ := by
        rw [mem_snocGraphCell, Fin.init_snoc]; exact fun h ↦ hx h.1
      rw [Set.indicator_of_notMem hm]
  refine ⟨fun x ↦ ?_, funext fun x ↦ ?_⟩
  · rw [hfib x]
    split_ifs
    · exact isIntegrable1D_indicator_singleton (ξ x)
    · exact isIntegrable1D_zero
  · rw [stepIntegral_apply, hfib x]
    split_ifs with hx
    · rw [integral1D_indicator_singleton, Set.indicator_of_mem hx]
    · rw [integral1D_zero, Set.indicator_of_notMem hx]

private def snocBandFiberSet {k r : ℕ} (ξ : Fin r → (Fin k → ℝ) → ℝ)
    (j : Fin (r + 1)) (x : Fin k → ℝ) : Set ℝ :=
  match r with
  | 0 => Set.univ
  | _ + 1 =>
    if h0 : j = 0 then Set.Iio (ξ 0 x)
    else if hl : j = Fin.last _ then Set.Ioi (ξ (Fin.last _) x)
    else
      Set.Ioo
        (ξ ⟨j.1 - 1, by
          have hjp : 0 < j.1 := Nat.pos_of_ne_zero fun hz ↦ h0 (Fin.ext hz)
          have hlt := j.2; omega⟩ x)
        (ξ ⟨j.1, by
          have hne : j.1 ≠ _ + 1 := fun heq ↦ hl (Fin.ext heq)
          have hlt := j.2; omega⟩ x)

private lemma stepIntegral_snocBandCell {k r : ℕ} {C : Set (Fin k → ℝ)}
    {ξ : Fin r → (Fin k → ℝ) → ℝ} (hξ_mono : ∀ x ∈ C, StrictMono fun i ↦ ξ i x)
    (j : Fin (r + 1)) :
    (∀ x : Fin k → ℝ, IsIntegrable1D (fun t ↦
      (snocBandCell C ξ j).indicator (fun _ ↦ (1 : ℝ)) (Fin.snoc x t))) ∧
    stepIntegral ((snocBandCell C ξ j).indicator (fun _ ↦ (1 : ℝ))) =
      fun x ↦ -(C.indicator (fun _ ↦ (1 : ℝ)) x) := by
  classical
  have hfib (x : Fin k → ℝ) :
      (fun t ↦ (snocBandCell C ξ j).indicator (fun _ ↦ (1 : ℝ)) (Fin.snoc x t)) =
        if x ∈ C then (snocBandFiberSet ξ j x).indicator (fun _ ↦ (1 : ℝ)) else 0 := by
    ext t
    by_cases hx : x ∈ C
    · simp only [hx, ↓reduceIte]
      have hm_iff (j' : Fin (r + 1)) (s : Set ℝ)
          (hs : t ∈ s ↔ (∀ i : Fin r, i.castSucc < j' → ξ i x < t) ∧
            (∀ i : Fin r, j' ≤ i.castSucc → t < ξ i x)) :
          (snocBandCell C ξ j').indicator (fun _ ↦ (1 : ℝ)) (Fin.snoc x t) =
            s.indicator (fun _ ↦ (1 : ℝ)) t := by
        by_cases ht : t ∈ s
        · have hm : Fin.snoc x t ∈ snocBandCell C ξ j' := by
            rw [mem_snocBandCell, Fin.init_snoc, Fin.snoc_last]; exact ⟨hx, hs.mp ht⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem ht]
        · have hm : Fin.snoc x t ∉ snocBandCell C ξ j' := by
            rw [mem_snocBandCell, Fin.init_snoc, Fin.snoc_last]
            exact fun h ↦ ht (hs.mpr ⟨h.2.1, h.2.2⟩)
          rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem ht]
      cases r with
      | zero =>
        refine hm_iff j Set.univ ⟨fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
          fun _ ↦ Set.mem_univ t⟩
      | succ m =>
        dsimp only [snocBandFiberSet]
        by_cases h0 : j = 0
        · simp only [h0, ↓reduceDIte]
          refine hm_iff 0 (Set.Iio (ξ 0 x)) ⟨fun ht ↦ ⟨fun i hi ↦ ?_, fun i _ ↦ ?_⟩,
            fun h ↦ h.2 0 (Fin.zero_le _)⟩
          · exact False.elim (Fin.not_lt_zero _ hi)
          · exact lt_of_lt_of_le ht ((hξ_mono x hx).monotone (Fin.zero_le i))
        · simp only [h0, ↓reduceDIte]
          by_cases hl : j = Fin.last (m + 1)
          · simp only [hl, ↓reduceDIte]
            refine hm_iff (Fin.last (m + 1)) (Set.Ioi (ξ (Fin.last m) x))
              ⟨fun ht ↦ ⟨fun i _ ↦ ?_, fun i hi ↦ ?_⟩,
               fun h ↦ h.1 (Fin.last m) (Fin.castSucc_lt_last _)⟩
            · exact lt_of_le_of_lt ((hξ_mono x hx).monotone (Fin.le_last i)) ht
            · exact False.elim (not_le.mpr (Fin.castSucc_lt_last i) hi)
          · simp only [hl, ↓reduceDIte]
            have hjp : 0 < j.1 := Nat.pos_of_ne_zero fun hz ↦ h0 (Fin.ext hz)
            have hjl : j.1 < m + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2)
              fun heq ↦ hl (Fin.ext heq)
            let i₀ : Fin (m + 1) := ⟨j.1 - 1, by omega⟩
            let i₁ : Fin (m + 1) := ⟨j.1, by omega⟩
            refine hm_iff j (Set.Ioo (ξ i₀ x) (ξ i₁ x))
              ⟨fun ⟨h1, h2⟩ ↦ ⟨fun l hl' ↦ ?_, fun l hl' ↦ ?_⟩,
               fun h ↦ ⟨h.1 i₀ (Fin.mk_lt_mk.mpr (by dsimp only [i₀]; omega)),
                 h.2 i₁ (Fin.le_def.mpr (by dsimp only [i₁]; exact le_rfl))⟩⟩
            · have hli : l ≤ i₀ := Fin.le_def.mpr (by
                have hlt : l.1 < j.1 := hl'
                dsimp only [i₀]; omega)
              exact lt_of_le_of_lt ((hξ_mono x hx).monotone hli) h1
            · have hil : i₁ ≤ l := Fin.le_def.mpr (by
                have hle : j.1 ≤ l.1 := hl'
                dsimp only [i₁]; exact hle)
              exact lt_of_lt_of_le h2 ((hξ_mono x hx).monotone hil)
    · simp only [hx, ↓reduceIte, Pi.zero_apply]
      have hm : Fin.snoc x t ∉ snocBandCell C ξ j := by
        rw [mem_snocBandCell, Fin.init_snoc]; exact fun h ↦ hx h.1
      rw [Set.indicator_of_notMem hm]
  refine ⟨fun x ↦ ?_, funext fun x ↦ ?_⟩
  · rw [hfib x]
    split_ifs
    · cases r with
      | zero => exact isIntegrable1D_indicator_univ
      | succ m =>
        dsimp only [snocBandFiberSet]
        split_ifs
        · exact isIntegrable1D_indicator_Iio _
        · exact isIntegrable1D_indicator_Ioi _
        · exact isIntegrable1D_indicator_Ioo _ _
    · exact isIntegrable1D_zero
  · rw [stepIntegral_apply, hfib x]
    split_ifs with hx
    · rw [Set.indicator_of_mem hx]
      cases r with
      | zero => exact integral1D_indicator_univ
      | succ m =>
        dsimp only [snocBandFiberSet]
        by_cases h0 : j = 0
        · simp only [h0, ↓reduceDIte]; exact integral1D_indicator_Iio _
        · simp only [h0, ↓reduceDIte]
          by_cases hl : j = Fin.last (m + 1)
          · simp only [hl, ↓reduceDIte]; exact integral1D_indicator_Ioi _
          · simp only [hl, ↓reduceDIte]
            have hjp : 0 < j.1 := Nat.pos_of_ne_zero fun hz ↦ h0 (Fin.ext hz)
            have hjl : j.1 < m + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2)
              fun heq ↦ hl (Fin.ext heq)
            exact integral1D_indicator_Ioo
              (hξ_mono x hx (Fin.mk_lt_mk.mpr (Nat.sub_lt hjp zero_lt_one)))
    · rw [Set.indicator_of_notMem hx, neg_zero, integral1D_zero]

private lemma snocCell_std_spec :
    ∀ {n : ℕ} {𝒞 : Set (Set (Fin n → ℝ))}, IsSnocCAD n 𝒞 →
      ∀ {E : Set (Fin n → ℝ)}, E ∈ 𝒞 →
        IsStdIntegrable (E.indicator (fun _ ↦ (1 : ℝ))) ∧
        (∀ d : ℕ, TauCeti.semialgebraicDim E = (d : WithBot ℕ∞) →
          stdIntegral (E.indicator (fun _ ↦ (1 : ℝ))) = (-1 : ℝ) ^ d)
  | 0, 𝒞, h𝒞, E, hE => by
    have hE_univ : E = Set.univ := by
      have hne := (h𝒞.isConnected hE).nonempty
      ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      obtain ⟨y, hy⟩ := hne; rwa [Subsingleton.elim x y]
    refine ⟨trivial, fun d hd ↦ ?_⟩
    rw [hE_univ, TauCeti.semialgebraicDim_univ] at hd
    have hd0 : d = 0 := by exact_mod_cast hd.symm
    subst hd0
    simp [hE_univ]
  | k + 1, 𝒞, h𝒞, E, hE => by
    let C := Fin.init '' E
    have hC : C ∈ Set.image Fin.init '' 𝒞 := Set.mem_image_of_mem _ hE
    obtain ⟨r, ξ, hξ_cont, hξ_sa, hξ_mono, hstack⟩ := h𝒞.exists_snocStackCells hC
    have hE_mem : E ∈ snocStackCells C ξ := (Set.ext_iff.mp hstack E).mp ⟨hE, rfl⟩
    obtain ⟨ih_int, ih_val⟩ := snocCell_std_spec h𝒞.image_init hC
    obtain ⟨dC, ψC, _, hCdim, hψC⟩ := h𝒞.image_init.exists_isSemialgebraicHomeomorph_openCube hC
    rcases mem_snocStackCells.mp hE_mem with ⟨i, hi⟩ | ⟨j, hj⟩
    · obtain ⟨hstep_int, hstep_eq⟩ := stepIntegral_snocGraphCell (C := C) (ξ := ξ i)
      have hstep_int' : ∀ x : Fin k → ℝ,
          IsIntegrable1D (fun t ↦ E.indicator (fun _ ↦ (1 : ℝ)) (Fin.snoc x t)) := by
        simpa [hi] using hstep_int
      have hstep_eq' : stepIntegral (E.indicator (fun _ ↦ (1 : ℝ))) =
          C.indicator (fun _ ↦ (1 : ℝ)) := by
        simpa [hi] using hstep_eq
      refine ⟨(isStdIntegrable_succ _).mpr ⟨hstep_int', hstep_eq' ▸ ih_int⟩, fun d hd ↦ ?_⟩
      obtain ⟨eG, _⟩ := isSemialgebraicHomeomorph_snocGraphCell (hξ_cont i) (hξ_sa i)
      let e := ((Homeomorph.setCongr hi.symm).trans eG).trans ψC
      have hE_dim : TauCeti.semialgebraicDim E = (dC : WithBot ℕ∞) :=
        TauCeti.semialgebraicDim_eq_of_isOpenEmbedding (h𝒞.isConnected hE).nonempty
          ((isOpen_openCube _).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding)
      have hdd : d = dC := by exact_mod_cast hd.symm.trans hE_dim
      rw [hdd, stdIntegral_succ, hstep_eq', ih_val dC hCdim]
    · obtain ⟨hstep_int, hstep_eq⟩ := stepIntegral_snocBandCell (C := C) (ξ := ξ) hξ_mono j
      have hstep_int' : ∀ x : Fin k → ℝ,
          IsIntegrable1D (fun t ↦ E.indicator (fun _ ↦ (1 : ℝ)) (Fin.snoc x t)) := by
        simpa [hj] using hstep_int
      have hstep_eq' : stepIntegral (E.indicator (fun _ ↦ (1 : ℝ))) =
          fun x ↦ -(C.indicator (fun _ ↦ (1 : ℝ)) x) := by
        simpa [hj] using hstep_eq
      refine ⟨(isStdIntegrable_succ _).mpr ⟨hstep_int', hstep_eq' ▸ ih_int.neg⟩, fun d hd ↦ ?_⟩
      obtain ⟨eB, heB⟩ := isSemialgebraicHomeomorph_snocBandCell
        (h𝒞.image_init.isSemialgebraic hC) hξ_cont hξ_sa hξ_mono j
      obtain ⟨eL, _⟩ := isSemialgebraicHomeomorph_snocProdIoo_lift hψC
      let e := ((Homeomorph.setCongr hj.symm).trans eB).trans eL
      have hE_dim :
          TauCeti.semialgebraicDim E = ((dC + 1 : ℕ) : WithBot ℕ∞) :=
        TauCeti.semialgebraicDim_eq_of_isOpenEmbedding (h𝒞.isConnected hE).nonempty
          ((isOpen_openCube _).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding)
      have hdd : d = dC + 1 := by exact_mod_cast hd.symm.trans hE_dim
      subst hdd
      rw [stdIntegral_succ, hstep_eq', stdIntegral_neg ih_int, ih_val dC hCdim, pow_succ]
      ring

/-- Every cell `E` of a `Fin.snoc` CAD of `ℝ^n` has standard-basis Schanuel integrable
indicator `1_E`. -/
theorem isStdIntegrable_snocCell {n : ℕ} {𝒞 : Set (Set (Fin n → ℝ))} (h𝒞 : IsSnocCAD n 𝒞)
    {E : Set (Fin n → ℝ)} (hE : E ∈ 𝒞) :
    IsStdIntegrable (E.indicator (fun _ ↦ (1 : ℝ))) :=
  (snocCell_std_spec h𝒞 hE).1

/-- For every cell `E` of a `Fin.snoc` CAD of `ℝ^n` of semialgebraic dimension `d`,
`stdIntegral (1_E) = (-1)^d`. -/
theorem stdIntegral_snocCell {n : ℕ} {𝒞 : Set (Set (Fin n → ℝ))} (h𝒞 : IsSnocCAD n 𝒞)
    {E : Set (Fin n → ℝ)} (hE : E ∈ 𝒞) {d : ℕ}
    (hd : TauCeti.semialgebraicDim E = (d : WithBot ℕ∞)) :
    stdIntegral (E.indicator (fun _ ↦ (1 : ℝ))) = (-1 : ℝ) ^ d :=
  (snocCell_std_spec h𝒞 hE).2 d hd

/-- Standard-basis Schanuel integrability of the indicator `1_A` for every semialgebraic set
`A ⊆ Fin n → ℝ`. -/
theorem isStdIntegrable_indicator_of_isSemialgebraic {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : TauCeti.IsSemialgebraic A) :
    IsStdIntegrable (A.indicator (fun _ ↦ (1 : ℝ))) := by
  classical
  obtain ⟨m, p, Φ, rfl⟩ := hA.exists_eq_setOf_sign_eval
  obtain ⟨𝒞, h𝒞, _, _, _, hinv⟩ := cad_theorem (Finset.univ.image p)
  let S : Set (Fin n → ℝ) := {x : Fin n → ℝ | Φ fun i ↦ SignType.sign (eval x (p i))}
  change IsStdIntegrable (S.indicator (fun _ ↦ (1 : ℝ)))
  have hadap : ∀ E ∈ 𝒞 n le_rfl, E ⊆ S ∨ Disjoint E S := fun E hE ↦
    TauCeti.subset_or_disjoint_setOf_sign (f := fun i x ↦ eval x (p i)) (fun i ↦ by
      have hmem : p i ∈ iteratedProjPolyAt n le_rfl (Finset.univ.image p) := by
        rw [iteratedProjPolyAt_self]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      exact hinv n le_rfl E hE (p i) hmem) Φ
  have hcad := h𝒞 n le_rfl
  let 𝒜 : Finset (Set (Fin n → ℝ)) := hcad.finite.toFinset.filter (· ⊆ S)
  have hind : S.indicator (fun _ ↦ (1 : ℝ)) =
      fun x ↦ ∑ E ∈ 𝒜, E.indicator (fun _ ↦ (1 : ℝ)) x := by
    ext x
    have hUnion : ⋃₀ {E ∈ 𝒞 n le_rfl | E ⊆ S} = S := hcad.sUnion_sep_subset hadap
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      have hxU : x ∈ ⋃₀ {E ∈ 𝒞 n le_rfl | E ⊆ S} := by rw [hUnion]; exact hx
      obtain ⟨E₀, hE₀, hxE₀⟩ := Set.mem_sUnion.mp hxU
      have hE₀𝒜 : E₀ ∈ 𝒜 := Finset.mem_filter.mpr ⟨hcad.finite.mem_toFinset.mpr hE₀.1, hE₀.2⟩
      rw [Finset.sum_eq_single E₀ (fun E hE hne ↦ by
          have hE𝒞 : E ∈ 𝒞 n le_rfl := hcad.finite.mem_toFinset.mp (Finset.mem_filter.mp hE).1
          have hdisj := hcad.isPartition.pairwiseDisjoint hE𝒞 hE₀.1 hne
          exact Set.indicator_of_notMem (Set.disjoint_left.mp hdisj.symm hxE₀) _)
        fun hnot ↦ absurd hE₀𝒜 hnot, Set.indicator_of_mem hxE₀]
    · rw [Set.indicator_of_notMem hx, Finset.sum_eq_zero]
      intro E hE
      have hEA : E ⊆ S := (Finset.mem_filter.mp hE).2
      exact Set.indicator_of_notMem (fun hxE ↦ hx (hEA hxE)) _
  rw [hind]
  exact isStdIntegrable_finset_sum 𝒜 (fun E ↦ E.indicator (fun _ ↦ (1 : ℝ))) fun E hE ↦
    isStdIntegrable_snocCell hcad (hcad.finite.mem_toFinset.mp (Finset.mem_filter.mp hE).1)

/-- For every semialgebraic set `A ⊆ Fin n → ℝ` and every ordered linear basis `v` of `ℝ^n`, the
indicator function `1_A` is Schanuel-integrable with respect to `v`. -/
theorem isIntegrableWrt_indicator_of_isSemialgebraic {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : TauCeti.IsSemialgebraic A) (v : Module.Basis (Fin n) ℝ (Fin n → ℝ)) :
    IsIntegrableWrt v (A.indicator (fun _ ↦ (1 : ℝ))) := by
  rw [isIntegrableWrt_def]
  have hcomp : (A.indicator (fun _ ↦ (1 : ℝ)) ∘ v.equivFun.symm) =
      (v.equivFun '' A).indicator (fun _ ↦ (1 : ℝ)) := by
    ext y
    have hm : v.equivFun.symm y ∈ A ↔ y ∈ v.equivFun '' A :=
      ⟨fun hy ↦ ⟨_, hy, v.equivFun.apply_symm_apply y⟩, fun ⟨_, hz, he⟩ ↦ he ▸ by simpa using hz⟩
    by_cases hy : y ∈ v.equivFun '' A
    · rw [Function.comp_apply, Set.indicator_of_mem (hm.mpr hy), Set.indicator_of_mem hy]
    · rw [Function.comp_apply, Set.indicator_of_notMem (mt hm.mp hy), Set.indicator_of_notMem hy]
  rw [hcomp]
  have hImg : TauCeti.IsSemialgebraic (v.equivFun '' A) := by
    have hpre : v.equivFun '' A = (fun y : Fin n → ℝ ↦ v.equivFun.symm y) ⁻¹' A := by
      ext y; exact ⟨fun ⟨x, hx, hy⟩ ↦ by simpa [← hy] using hx,
        fun hy ↦ ⟨v.equivFun.symm y, hy, v.equivFun.apply_symm_apply y⟩⟩
    rw [hpre]
    have hep : ∃ p : Fin n → MvPolynomial (Fin n) ℝ,
        ∀ y, v.equivFun.symm y = fun i ↦ eval y (p i) := by
      refine ⟨fun i ↦ ∑ j : Fin n, C (v.equivFun.symm (Pi.single j 1) i) * X j,
        fun y ↦ funext fun i ↦ ?_⟩
      have hy : y = ∑ j : Fin n, y j • Pi.single j 1 := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
        eval_sum, eval_mul, eval_C, eval_X, mul_comm]
    rcases hep with ⟨p, hp⟩
    rw [show (fun y : Fin n → ℝ ↦ v.equivFun.symm y) = fun y i ↦ eval y (p i) from funext hp]
    exact hA.preimage_eval p
  exact isStdIntegrable_indicator_of_isSemialgebraic hImg

end Prop4_1

/-! ### Section 2: Local Smooth Extension of Simple Root Functions (Lemma 4.2) -/

section Lemma4_2

private lemma isInvertible_smul_id_real {c : ℝ} (hc : c ≠ 0) :
    (c • ContinuousLinearMap.id ℝ ℝ).IsInvertible := by
  refine ⟨
    { toFun := c • ContinuousLinearMap.id ℝ ℝ
      invFun := c⁻¹ • ContinuousLinearMap.id ℝ ℝ
      map_add' := fun x y ↦ by simp [mul_add]
      map_smul' := fun r x ↦ by simp; ring
      left_inv := fun x ↦ by simp [hc]
      right_inv := fun x ↦ by simp [hc]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, rfl⟩

/-- Let `C ⊆ ℝ^n` be locally path-connected, and let `ξ : C → ℝ` be continuous such
that `ξ(x)` is a simple root of `g ∈ ℝ[X_1, …, X_{n+1}]` for every `x ∈ C`. Then for every
`x₀ ∈ C`, there exist an open neighborhood `W ⊆ ℝ^n` of `x₀` and a smooth function `ξ' : ℝ^n → ℝ`
(`ContDiffOn ℝ ⊤ ξ' W`, in fact `ContDiffAt ℝ ⊤ ξ' x` for all `x ∈ W`) agreeing with `ξ` on
`Subtype.val ⁻¹' W` and satisfying for every `x ∈ W` and every `k : Fin n` the implicit partial
derivative identity
`fderiv ℝ ξ' x (Pi.single k 1) = -(eval (Fin.snoc x (ξ' x)) (pderiv (Fin.last n) g))⁻¹ *
  eval (Fin.snoc x (ξ' x)) (pderiv k.castSucc g)`. -/
theorem exists_contDiffOn_extend_simple_root {n : ℕ} {C : Set (Fin n → ℝ)}
    [LocallyPathConnectedSpace C]
    (ξ : C → ℝ) (hξ_cont : Continuous ξ)
    (g : MvPolynomial (Fin (n + 1)) ℝ)
    (hξ_root : ∀ x : C, eval (Fin.snoc x.1 (ξ x)) g = 0)
    (hξ_simple : ∀ x : C, eval (Fin.snoc x.1 (ξ x)) (pderiv (Fin.last n) g) ≠ 0)
    (x₀ : Fin n → ℝ) (hx₀ : x₀ ∈ C) :
    ∃ (W : Set (Fin n → ℝ)) (ξ' : (Fin n → ℝ) → ℝ),
      IsOpen W ∧ x₀ ∈ W ∧
      ContDiffOn ℝ (⊤ : ℕ∞ω) ξ' W ∧
      (∀ x ∈ W, eval (Fin.snoc x (ξ' x)) g = 0) ∧
      (∀ x (hxC : x ∈ C), x ∈ W → ξ' x = ξ ⟨x, hxC⟩) ∧
      (∀ x ∈ W, ∀ k : Fin n,
        fderiv ℝ ξ' x (Pi.single k 1) =
          -(eval (Fin.snoc x (ξ' x)) (pderiv (Fin.last n) g))⁻¹ *
            eval (Fin.snoc x (ξ' x)) (pderiv k.castSucc g)) := by
  classical
  let x₀C : C := ⟨x₀, hx₀⟩
  let y₀ : ℝ := ξ x₀C
  let F : ((Fin n → ℝ) × ℝ) → ℝ := fun p ↦ eval (Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2) g
  let L : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      map_add' := fun p q ↦ by ext i; cases i using Fin.lastCases <;> simp
      map_smul' := fun c p ↦ by ext i; cases i using Fin.lastCases <;> simp }
  let Lc : ((Fin n → ℝ) × ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    { toLinearMap := L, cont := L.continuous_of_finiteDimensional }
  have hF_analytic : AnalyticOnNhd ℝ F Set.univ := AnalyticOnNhd.eval_linearMap L g
  have hF_top : ContDiffAt ℝ (⊤ : ℕ∞ω) F (x₀, y₀) :=
    (hF_analytic (x₀, y₀) (Set.mem_univ _)).contDiffAt
  have hF_fderiv : ∀ p : (Fin n → ℝ) × ℝ,
      HasFDerivAt F
        ((∑ j : Fin (n + 1), eval (Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2) (pderiv j g) •
          (ContinuousLinearMap.proj j : (Fin (n + 1) → ℝ) →L[ℝ] ℝ)) ∘SL Lc) p := by
    intro p
    exact (g.hasFDerivAt_eval (Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2)).comp p Lc.hasFDerivAt
  have hF_fderiv_inr : ∀ p : (Fin n → ℝ) × ℝ,
      (fderiv ℝ F p ∘SL ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ) =
        eval (Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2) (pderiv (Fin.last n) g) •
          ContinuousLinearMap.id ℝ ℝ := by
    intro p
    rw [(hF_fderiv p).fderiv]
    ext
    simp [Lc, L, sum_apply, smul_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have hF_fderiv_inl : ∀ p : (Fin n → ℝ) × ℝ,
      (fderiv ℝ F p ∘SL ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ) =
        ∑ k : Fin n, eval (Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2) (pderiv k.castSucc g) •
          (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ) := by
    intro p
    rw [(hF_fderiv p).fderiv]
    ext v
    simp [Lc, L, sum_apply, smul_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have if₂ : (fderiv ℝ F (x₀, y₀) ∘SL ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ).IsInvertible := by
    rw [hF_fderiv_inr]
    exact isInvertible_smul_id_real (hξ_simple x₀C)
  have htop_ne : (⊤ : ℕ∞ω) ≠ 0 := by simp
  let ξ' : (Fin n → ℝ) → ℝ := hF_top.implicitFunction htop_ne if₂
  have hξ'_self : ξ' x₀ = y₀ := hF_top.implicitFunction_apply_self htop_ne if₂
  have hξ'_root_ev := hF_top.eventually_apply_implicitFunction htop_ne if₂
  have hξ'_iff_ev := hF_top.eventually_apply_eq_iff_implicitFunction htop_ne if₂
  have hξ'_cd : ContDiffAt ℝ (⊤ : ℕ∞ω) ξ' x₀ := hF_top.contDiffAt_implicitFunction htop_ne if₂
  have hF_x₀ : F (x₀, y₀) = 0 := hξ_root x₀C
  obtain ⟨U₁, hU₁_root, hU₁_open, hx₀U₁⟩ := eventually_nhds_iff.mp hξ'_root_ev
  obtain ⟨U₂, hU₂_iff, hU₂_open, hxyU₂⟩ := eventually_nhds_iff.mp hξ'_iff_ev
  have hξ'_cd_ev : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ (⊤ : ℕ∞ω) ξ' x :=
    hξ'_cd.analyticAt.eventually_analyticAt.mono fun _ hx ↦ hx.contDiffAt
  have hsnoc_cont : ContinuousAt (fun x : Fin n → ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) x (ξ' x)) x₀ := by
    refine continuousAt_pi.mpr fun i ↦ ?_
    cases i using Fin.lastCases with
    | cast j => simpa using (continuous_apply j).continuousAt
    | last => simpa using hξ'_cd.continuousAt
  have hξ'_simple_ev : ∀ᶠ x in 𝓝 x₀,
      eval (Fin.snoc (α := fun _ ↦ ℝ) x (ξ' x)) (pderiv (Fin.last n) g) ≠ 0 := by
    have hcont : ContinuousAt
        (fun x ↦ eval (Fin.snoc (α := fun _ ↦ ℝ) x (ξ' x)) (pderiv (Fin.last n) g)) x₀ :=
      (MvPolynomial.continuous_eval _).continuousAt.comp hsnoc_cont
    exact hcont.eventually_ne (by simpa [hξ'_self] using hξ_simple x₀C)
  have hU₂_x_ev : ∀ᶠ x in 𝓝 x₀, (x, ξ' x) ∈ U₂ := by
    have hcont : ContinuousAt (fun x : Fin n → ℝ ↦ (x, ξ' x)) x₀ :=
      continuousAt_id.prodMk hξ'_cd.continuousAt
    exact hcont.eventually_mem (hU₂_open.mem_nhds (by simpa [hξ'_self] using hxyU₂))
  obtain ⟨U₃, hU₃_cd, hU₃_open, hx₀U₃⟩ := eventually_nhds_iff.mp hξ'_cd_ev
  obtain ⟨U₄, hU₄_simp, hU₄_open, hx₀U₄⟩ := eventually_nhds_iff.mp hξ'_simple_ev
  obtain ⟨U₅, hU₅_u2, hU₅_open, hx₀U₅⟩ := eventually_nhds_iff.mp hU₂_x_ev
  let W₀ := U₁ ∩ U₃ ∩ U₄ ∩ U₅
  have hW₀_open : IsOpen W₀ := ((hU₁_open.inter hU₃_open).inter hU₄_open).inter hU₅_open
  have hx₀W₀ : x₀ ∈ W₀ := ⟨⟨⟨hx₀U₁, hx₀U₃⟩, hx₀U₄⟩, hx₀U₅⟩
  let V₀ : Set C := Subtype.val ⁻¹' W₀
  have hV₀_open : IsOpen V₀ := hW₀_open.preimage continuous_subtype_val
  have hx₀V₀ : x₀C ∈ V₀ := hx₀W₀
  let K₀ : Set C := pathComponentIn V₀ x₀C
  have hK₀_open : IsOpen K₀ := hV₀_open.pathComponentIn x₀C
  have hK₀_conn : IsConnected K₀ :=
    (isPathConnected_pathComponentIn hx₀V₀).isConnected
  have hK₀_sub : K₀ ⊆ V₀ := pathComponentIn_subset
  obtain ⟨W_comp, hWcomp_open, hWcomp_eq⟩ := isOpen_induced_iff.mp hK₀_open
  let W := W₀ ∩ W_comp
  have hW_open : IsOpen W := hW₀_open.inter hWcomp_open
  have hx₀K₀ : x₀C ∈ K₀ := mem_pathComponentIn_self hx₀V₀
  have hx₀W : x₀ ∈ W := ⟨hx₀W₀, by simpa [← hWcomp_eq] using hx₀K₀⟩
  have hpre_W : (Subtype.val : C → Fin n → ℝ) ⁻¹' W = K₀ := by
    ext x
    constructor
    · rintro ⟨_, hxW⟩
      change x ∈ Subtype.val ⁻¹' W_comp at hxW
      rwa [hWcomp_eq] at hxW
    · intro hxK
      refine ⟨hK₀_sub hxK, ?_⟩
      change x ∈ Subtype.val ⁻¹' W_comp
      rwa [hWcomp_eq]
  let C_W : Set K₀ := {z : K₀ | ξ' z.1.1 = ξ z.1}
  have hCW_ne : C_W.Nonempty := ⟨⟨x₀C, hx₀K₀⟩, hξ'_self⟩
  have hCW_closed : IsClosed C_W := by
    have hcdW : ContDiffOn ℝ (⊤ : ℕ∞ω) ξ' W := fun x hxW ↦
      (hU₃_cd x hxW.1.1.1.2).contDiffWithinAt
    have hcont1 : Continuous (fun z : K₀ ↦ ξ' z.1.1) :=
      hcdW.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        fun z ↦ by
          have hz : z.1 ∈ (Subtype.val : C → Fin n → ℝ) ⁻¹' W := by rw [hpre_W]; exact z.2
          exact hz
    have hcont2 : Continuous (fun z : K₀ ↦ ξ z.1) := hξ_cont.comp continuous_subtype_val
    exact isClosed_eq hcont1 hcont2
  have hCW_open : IsOpen C_W := by
    rw [isOpen_iff_forall_mem_open]
    rintro z hz
    have hW₀z : z.1.1 ∈ W₀ := hK₀_sub z.2
    have hzu2 : (z.1.1, ξ z.1) ∈ U₂ := by
      rw [← (hz : ξ' z.1.1 = ξ z.1)]
      exact hU₅_u2 z.1.1 hW₀z.2
    let G_ξ : K₀ → (Fin n → ℝ) × ℝ := fun w ↦ (w.1.1, ξ w.1)
    have hG_cont : Continuous G_ξ :=
      (continuous_subtype_val.comp continuous_subtype_val).prodMk
        (hξ_cont.comp continuous_subtype_val)
    let V : Set K₀ := G_ξ ⁻¹' U₂
    have hV_open : IsOpen V := hU₂_open.preimage hG_cont
    refine ⟨V, fun w hw ↦ ?_, hV_open, hzu2⟩
    have hw_root : F (w.1.1, ξ w.1) = F (x₀, y₀) := (hξ_root w.1).trans hF_x₀.symm
    exact (hU₂_iff (w.1.1, ξ w.1) hw).mp hw_root
  refine ⟨W, ξ', hW_open, hx₀W, ?_, ?_, ?_, ?_⟩
  · exact fun x hx ↦ (hU₃_cd x hx.1.1.1.2).contDiffWithinAt
  · intro x hx
    have hFx := (hU₁_root x hx.1.1.1.1).trans hF_x₀
    exact hFx
  · intro x hxC hxW
    have hmemK : (⟨x, hxC⟩ : C) ∈ K₀ := by
      have : (⟨x, hxC⟩ : C) ∈ (Subtype.val : C → Fin n → ℝ) ⁻¹' W := hxW
      rwa [hpre_W] at this
    have _ : PreconnectedSpace K₀ :=
      isPreconnected_iff_preconnectedSpace.mp hK₀_conn.isPreconnected
    have hclopen : IsClopen C_W := ⟨hCW_closed, hCW_open⟩
    have hfull := hclopen.eq_univ hCW_ne
    have hm : (⟨⟨x, hxC⟩, hmemK⟩ : K₀) ∈ C_W := by rw [hfull]; trivial
    exact hm
  · intro x hxW k
    have hcd_x : ContDiffAt ℝ (⊤ : ℕ∞ω) ξ' x := hU₃_cd x hxW.1.1.1.2
    have hdiff_x : DifferentiableAt ℝ ξ' x := hcd_x.differentiableAt (by simp)
    have hev_root : ∀ᶠ y in 𝓝 x, F (y, ξ' y) = 0 :=
      Filter.eventually_of_mem (hU₁_open.mem_nhds hxW.1.1.1.1) fun y hy ↦
        (hU₁_root y hy).trans hF_x₀
    have hF_diff : DifferentiableAt ℝ F (x, ξ' x) :=
      (hF_analytic (x, ξ' x) (Set.mem_univ _)).differentiableAt
    have hcomp_diff : HasFDerivAt (fun y ↦ F (y, ξ' y))
        (fderiv ℝ F (x, ξ' x) ∘L
          (ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (fderiv ℝ ξ' x)) x := by
      have h_id_prod : HasFDerivAt (fun y : Fin n → ℝ ↦ (y, ξ' y))
          ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (fderiv ℝ ξ' x)) x :=
        (hasFDerivAt_id x).prodMk hdiff_x.hasFDerivAt
      exact hF_diff.hasFDerivAt.comp x h_id_prod
    have hzero : fderiv ℝ (fun y ↦ F (y, ξ' y)) x = 0 := by
      have : (fun y ↦ F (y, ξ' y)) =ᶠ[𝓝 x] 0 := hev_root
      rw [this.fderiv_eq, fderiv_zero, Pi.zero_apply]
    have hlin : (fderiv ℝ F (x, ξ' x) ∘L
        (ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (fderiv ℝ ξ' x)) (Pi.single k 1) = 0 := by
      rw [← hcomp_diff.fderiv, hzero, zero_apply]
    have hsplit : ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (fderiv ℝ ξ' x)) (Pi.single k 1) =
        ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ (Pi.single k 1) +
          ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ (fderiv ℝ ξ' x (Pi.single k 1)) := by
      ext <;> simp
    rw [ContinuousLinearMap.comp_apply, hsplit, map_add] at hlin
    have h_inl := congrArg (fun φ : (Fin n → ℝ) →L[ℝ] ℝ ↦ φ (Pi.single k 1))
      (hF_fderiv_inl (x, ξ' x))
    have h_inr := congrArg (fun φ : ℝ →L[ℝ] ℝ ↦ φ (fderiv ℝ ξ' x (Pi.single k 1)))
      (hF_fderiv_inr (x, ξ' x))
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.id_apply] at h_inl h_inr
    have h_inl' : fderiv ℝ F (x, ξ' x) (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ (Pi.single k 1)) =
        eval (Fin.snoc (α := fun _ ↦ ℝ) x (ξ' x)) (pderiv k.castSucc g) := by
      rw [h_inl, Finset.sum_eq_single k (fun l _ hl ↦ by simp [hl.symm])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp
    rw [h_inl', h_inr] at hlin
    have hne : eval (Fin.snoc (α := fun _ ↦ ℝ) x (ξ' x)) (pderiv (Fin.last n) g) ≠ 0 :=
      hU₄_simp x hxW.1.1.2
    have heq : eval (Fin.snoc (α := fun _ ↦ ℝ) x (ξ' x)) (pderiv (Fin.last n) g) *
        fderiv ℝ ξ' x (Pi.single k 1) =
        -eval (Fin.snoc (α := fun _ ↦ ℝ) x (ξ' x)) (pderiv k.castSucc g) := by
      linarith
    calc fderiv ℝ ξ' x (Pi.single k 1)
        = (eval (Fin.snoc (α := fun _ ↦ ℝ) x (ξ' x)) (pderiv (Fin.last n) g))⁻¹ *
            (eval (Fin.snoc (α := fun _ ↦ ℝ) x (ξ' x)) (pderiv (Fin.last n) g) *
              fderiv ℝ ξ' x (Pi.single k 1)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      _ = -(eval (Fin.snoc (α := fun _ ↦ ℝ) x (ξ' x)) (pderiv (Fin.last n) g))⁻¹ *
            eval (Fin.snoc (α := fun _ ↦ ℝ) x (ξ' x)) (pderiv k.castSucc g) := by
          rw [heq]; ring

end Lemma4_2

/-! ### Section 3: Piecewise Monotonicity and Constancy of Root Functions (Remark 4.3) -/

section Remark4_3

private lemma openIntervalOrRay_preconnected {I : Set ℝ} (hI : I.IsOpenIntervalOrRay) :
    IsOpen I ∧ Convex ℝ I ∧ IsPreconnected I := by
  rcases Set.isOpenIntervalOrRay_iff.mp hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact ⟨isOpen_empty, convex_empty, isPreconnected_empty⟩
  · exact ⟨isOpen_univ, convex_univ, isPreconnected_univ⟩
  · exact ⟨isOpen_Iio, convex_Iio b, isPreconnected_Iio⟩
  · exact ⟨isOpen_Ioi, convex_Ioi a, isPreconnected_Ioi⟩
  · exact ⟨isOpen_Ioo, convex_Ioo a b, isPreconnected_Ioo⟩

private lemma pderiv_iterate_mem_or_zero {L : Finset (MvPolynomial (Fin 2) ℝ)}
    (hL : ∀ p ∈ L, pderiv (1 : Fin 2) p ∈ L ∨ pderiv (1 : Fin 2) p = 0)
    {p : MvPolynomial (Fin 2) ℝ} (hp : p ∈ L) :
    ∀ k : ℕ, (pderiv (1 : Fin 2))^[k] p ∈ L ∨ (pderiv (1 : Fin 2))^[k] p = 0
  | 0 => Or.inl hp
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    rcases pderiv_iterate_mem_or_zero hL hp k with hk | hk
    · exact hL _ hk
    · right; rw [hk, map_zero]

/-- Let `I ⊆ ℝ` be an open interval/ray and let `C := {x : Fin 1 → ℝ | x 0 ∈ I}`. Suppose
`L ⊆ L₁ ⊆ ℝ[X_1, X_2]` with `L` closed under `∂/∂y` (modulo `0`), `ξ : Fin 1 → ℝ → ℝ` is
continuous on `C` and has multiplicity `m ≥ 1` as a root of `f ∈ L` (meaning
`g_ξ := (∂/∂y)^{m-1} f` vanishes on the graph of `ξ` while `(∂/∂y)^m f` does not vanish on the
graph of `ξ`), `∂g_ξ/∂x` is either in `L₁` or constant, and `snocGraphCell C ξ` is
`L₁`-sign-invariant. Then `t ↦ ξ (fun _ ↦ t)` is either constant, strictly increasing
(`StrictMonoOn`), or strictly decreasing (`StrictAntiOn`) on `I`. -/
theorem monotone_root_of_closed_pderiv_one
    {L L₁ : Finset (MvPolynomial (Fin 2) ℝ)} (hL_sub : L ⊆ L₁)
    (hL_closed : ∀ p ∈ L, pderiv (1 : Fin 2) p ∈ L ∨ pderiv (1 : Fin 2) p = 0)
    {I : Set ℝ} (hI : I.IsOpenIntervalOrRay)
    (ξ : (Fin 1 → ℝ) → ℝ) (hξ_cont : ContinuousOn ξ {x : Fin 1 → ℝ | x 0 ∈ I})
    {f : MvPolynomial (Fin 2) ℝ} (hfL : f ∈ L)
    {m : ℕ} (hm_pos : 1 ≤ m)
    (hξ_root : ∀ t ∈ I,
      eval (Fin.snoc (fun _ : Fin 1 ↦ t) (ξ (fun _ ↦ t))) ((pderiv (1 : Fin 2))^[m - 1] f) = 0)
    (hξ_simple : ∀ t ∈ I,
      eval (Fin.snoc (fun _ : Fin 1 ↦ t) (ξ (fun _ ↦ t))) ((pderiv (1 : Fin 2))^[m] f) ≠ 0)
    (hdx : pderiv (0 : Fin 2) ((pderiv (1 : Fin 2))^[m - 1] f) ∈ L₁ ∨
      ∃ c : ℝ, pderiv (0 : Fin 2) ((pderiv (1 : Fin 2))^[m - 1] f) = MvPolynomial.C c)
    (hinv : IsPolySignInvariant L₁ (snocGraphCell {x : Fin 1 → ℝ | x 0 ∈ I} ξ)) :
    (∀ s ∈ I, ∀ t ∈ I, ξ (fun _ ↦ s) = ξ (fun _ ↦ t)) ∨
    StrictMonoOn (fun t ↦ ξ (fun _ ↦ t)) I ∨
    StrictAntiOn (fun t ↦ ξ (fun _ ↦ t)) I := by
  let gξ : MvPolynomial (Fin 2) ℝ := (pderiv (1 : Fin 2))^[m - 1] f
  have hdgξ_eq : pderiv (1 : Fin 2) gξ = (pderiv (1 : Fin 2))^[m] f := by
    have hs := Function.iterate_succ_apply' (pderiv (1 : Fin 2)) (m - 1) f
    change (pderiv (1 : Fin 2)) gξ = (pderiv (1 : Fin 2))^[m] f
    have hsucc : Nat.succ (m - 1) = m := Nat.sub_add_cancel hm_pos
    simpa only [gξ, hsucc] using hs.symm
  have hsign_x : TauCeti.SignInvariant
      (fun y : Fin 2 → ℝ ↦ eval y (pderiv (0 : Fin 2) gξ))
      (snocGraphCell {x : Fin 1 → ℝ | x 0 ∈ I} ξ) := by
    rcases hdx with hmem | ⟨c, hc⟩
    · exact hinv _ hmem
    · rw [TauCeti.signInvariant_def]; intro x _ y _
      change SignType.sign (eval x (pderiv (0 : Fin 2) ((pderiv (1 : Fin 2))^[m - 1] f))) =
        SignType.sign (eval y (pderiv (0 : Fin 2) ((pderiv (1 : Fin 2))^[m - 1] f)))
      rw [hc, MvPolynomial.eval_C, MvPolynomial.eval_C]
  have hsign_y : TauCeti.SignInvariant
      (fun y : Fin 2 → ℝ ↦ eval y (pderiv (1 : Fin 2) gξ))
      (snocGraphCell {x : Fin 1 → ℝ | x 0 ∈ I} ξ) := by
    rw [hdgξ_eq]
    rcases pderiv_iterate_mem_or_zero hL_closed hfL m with hmem | hzero
    · exact hinv _ (hL_sub hmem)
    · rw [TauCeti.signInvariant_def]; intro x _ y _; simp [hzero]
  let C : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | x 0 ∈ I}
  obtain ⟨hI_open, hI_conv, hI_preconn⟩ := openIntervalOrRay_preconnected hI
  rcases I.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact Or.inl fun s hs ↦ False.elim hs
  let e1 : ℝ ≃ₜ (Fin 1 → ℝ) :=
    { toFun := fun t _ ↦ t
      invFun := fun x ↦ x 0
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ funext fun i ↦ by rw [Fin.eq_zero i]
      continuous_toFun := continuous_pi fun _ ↦ continuous_id
      continuous_invFun := continuous_apply 0 }
  have hC_eq : C = e1 '' I := by
    ext x
    refine ⟨fun hx ↦ ⟨x 0, hx, funext fun i ↦ by rw [Fin.eq_zero i]; rfl⟩, ?_⟩
    rintro ⟨t, ht, rfl⟩
    exact ht
  have hC_open : IsOpen C := by
    rw [hC_eq]
    exact e1.isOpen_image.mpr hI_open
  let φ : ℝ → ℝ := fun t ↦ ξ (fun _ ↦ t)
  have hφ_cont : ContinuousOn φ I :=
    hξ_cont.comp e1.continuous.continuousOn fun t ht ↦ ht
  have hC_loc : IsOpen C := hC_open
  have _ : LocallyPathConnectedSpace C := hC_loc.locallyPathConnectedSpace
  have hξC_cont : Continuous (fun x : C ↦ ξ x.1) :=
    continuousOn_iff_continuous_domRestrict.mp hξ_cont
  have hφ_diff : ∀ t ∈ I, ∃ d : ℝ, HasDerivAt φ d t ∧
      d = -(eval (Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin 1 ↦ t) (φ t)) (pderiv (1 : Fin 2) gξ))⁻¹ *
        eval (Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin 1 ↦ t) (φ t)) (pderiv (0 : Fin 2) gξ) := by
    intro t ht
    have hroot : ∀ x : C, eval (Fin.snoc (α := fun _ ↦ ℝ) x.1 (ξ x.1)) gξ = 0 := fun x ↦ by
      have hx : x.1 = fun _ : Fin 1 ↦ x.1 0 := funext fun i ↦ by rw [Fin.eq_zero i]
      conv_lhs => rw [hx]
      exact hξ_root (x.1 0) x.2
    have hsimple : ∀ x : C,
        eval (Fin.snoc (α := fun _ ↦ ℝ) x.1 (ξ x.1)) (pderiv (Fin.last 1) gξ) ≠ 0 := fun x ↦ by
      have hx : x.1 = fun _ : Fin 1 ↦ x.1 0 := funext fun i ↦ by rw [Fin.eq_zero i]
      conv_lhs => rw [hx]
      change eval (Fin.snoc (fun _ : Fin 1 ↦ x.1 0) (ξ (fun _ ↦ x.1 0)))
        (pderiv (1 : Fin 2) gξ) ≠ 0
      rw [hdgξ_eq]
      exact hξ_simple (x.1 0) x.2
    obtain ⟨W, ξ', hW_open, hx₀W, hcd, _, hagree, hfderiv⟩ :=
      exists_contDiffOn_extend_simple_root (fun x : C ↦ ξ x.1) hξC_cont gξ hroot
        hsimple (e1 t) ht
    have hcd_at : ContDiffAt ℝ (⊤ : ℕ∞ω) ξ' (e1 t) :=
      (hcd (e1 t) hx₀W).contDiffAt (hW_open.mem_nhds hx₀W)
    have hdiff_at : DifferentiableAt ℝ ξ' (e1 t) := hcd_at.differentiableAt (by simp)
    let L1 : ℝ →L[ℝ] (Fin 1 → ℝ) :=
      ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ
    have hcomp_fderiv : HasFDerivAt (fun s ↦ ξ' (e1 s))
        ((fderiv ℝ ξ' (e1 t)).comp L1) t :=
      hdiff_at.hasFDerivAt.comp t L1.hasFDerivAt
    have hL1_eq : L1 1 = Pi.single (0 : Fin 1) (1 : ℝ) := by
      ext i; rw [Fin.eq_zero i]; simp [L1]
    have hcomp_deriv : HasDerivAt (fun s ↦ ξ' (e1 s))
        ((fderiv ℝ ξ' (e1 t)) (Pi.single (0 : Fin 1) 1)) t := by
      have h1 := hcomp_fderiv.hasDerivAt
      simpa [ContinuousLinearMap.comp_apply, hL1_eq] using h1
    have h_ev_eq : (fun s ↦ ξ' (e1 s)) =ᶠ[𝓝 t] φ := by
      have hnh : e1 ⁻¹' W ∈ 𝓝 t := (hW_open.preimage e1.continuous).mem_nhds hx₀W
      have hI_nh : I ∈ 𝓝 t := hI_open.mem_nhds ht
      filter_upwards [hnh, hI_nh] with s hsW hsI
      exact hagree (e1 s) hsI hsW
    refine ⟨fderiv ℝ ξ' (e1 t) (Pi.single (0 : Fin 1) 1),
      hcomp_deriv.congr_of_eventuallyEq h_ev_eq.symm, ?_⟩
    have hf0 := hfderiv (e1 t) hx₀W 0
    have hξeq : ξ' (e1 t) = φ t := hagree (e1 t) ht hx₀W
    change fderiv ℝ ξ' (e1 t) (Pi.single 0 1) =
      -(eval (Fin.snoc (α := fun _ ↦ ℝ) (e1 t) (φ t)) (pderiv (1 : Fin 2) gξ))⁻¹ *
        eval (Fin.snoc (α := fun _ ↦ ℝ) (e1 t) (φ t)) (pderiv (0 : Fin 2) gξ)
    simpa [hξeq, Fin.last] using hf0
  have hmem_graph : ∀ t ∈ I,
      Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin 1 ↦ t) (φ t) ∈ snocGraphCell C ξ := fun t ht ↦ by
    rw [mem_snocGraphCell, Fin.init_snoc, Fin.snoc_last]
    exact ⟨ht, rfl⟩
  let y₀ := Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin 1 ↦ t₀) (φ t₀)
  have hy₀_mem : y₀ ∈ snocGraphCell C ξ := hmem_graph t₀ ht₀
  have h_all_deriv : ∀ t ∈ I, deriv φ t =
      -(eval (Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin 1 ↦ t) (φ t)) (pderiv (1 : Fin 2) gξ))⁻¹ *
        eval (Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin 1 ↦ t) (φ t)) (pderiv (0 : Fin 2) gξ) :=
    fun t ht ↦ by
      obtain ⟨d, hd1, hd2⟩ := hφ_diff t ht
      rw [hd1.deriv, hd2]
  have hsgn_x : ∀ t ∈ I,
      SignType.sign (eval (Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin 1 ↦ t) (φ t))
        (pderiv (0 : Fin 2) gξ)) =
      SignType.sign (eval y₀ (pderiv (0 : Fin 2) gξ)) := fun t ht ↦ by
    rw [TauCeti.signInvariant_def] at hsign_x
    exact hsign_x _ (hmem_graph t ht) _ hy₀_mem
  have hsgn_y : ∀ t ∈ I,
      SignType.sign (eval (Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin 1 ↦ t) (φ t))
        (pderiv (1 : Fin 2) gξ)) =
      SignType.sign (eval y₀ (pderiv (1 : Fin 2) gξ)) := fun t ht ↦ by
    rw [TauCeti.signInvariant_def] at hsign_y
    exact hsign_y _ (hmem_graph t ht) _ hy₀_mem
  by_cases hx0 : eval y₀ (pderiv (0 : Fin 2) gξ) = 0
  · refine Or.inl (fun s hs t ht ↦
      hI_open.is_const_of_deriv_eq_zero hI_preconn (f := φ) ?_ ?_ hs ht)
    · exact fun r hr ↦ (hφ_diff r hr).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro r hr
      have hsr := hsgn_x r hr
      rw [hx0, sign_zero] at hsr
      have hr0 : eval (Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin 1 ↦ r) (φ r))
          (pderiv (0 : Fin 2) gξ) = 0 := sign_eq_zero_iff.mp hsr
      change deriv φ r = 0
      rw [h_all_deriv r hr, hr0, mul_zero]
  · have hderiv_nz : ∀ t ∈ I, deriv φ t ≠ 0 ∧
        SignType.sign (deriv φ t) = SignType.sign (deriv φ t₀) := fun t ht ↦ by
      have hsx := hsgn_x t ht
      have hsy := hsgn_y t ht
      have hx_t : eval (Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin 1 ↦ t) (φ t))
          (pderiv (0 : Fin 2) gξ) ≠ 0 :=
        fun h ↦ hx0 (sign_eq_zero_iff.mp (by rw [← hsx, h, sign_zero]))
      have hy_t : eval (Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin 1 ↦ t) (φ t))
          (pderiv (1 : Fin 2) gξ) ≠ 0 := by
        rw [hdgξ_eq]; exact hξ_simple t ht
      rw [h_all_deriv t ht, h_all_deriv t₀ ht₀]
      refine ⟨mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hy_t)) hx_t, ?_⟩
      have hsy_inv : SignType.sign
          ((eval (Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin 1 ↦ t) (φ t))
            (pderiv (1 : Fin 2) gξ))⁻¹) =
          SignType.sign ((eval y₀ (pderiv (1 : Fin 2) gξ))⁻¹) := by
        rcases lt_trichotomy (eval (Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin 1 ↦ t) (φ t))
            (pderiv (1 : Fin 2) gξ)) 0 with ha | ha | ha <;>
          rcases lt_trichotomy (eval y₀ (pderiv (1 : Fin 2) gξ)) 0 with hb | hb | hb
        · simp [inv_lt_zero.mpr ha, inv_lt_zero.mpr hb]
        · have h1 := hsy; rw [sign_eq_neg_one_iff.mpr ha, hb, sign_zero] at h1; cases h1
        · have h1 := hsy; rw [sign_eq_neg_one_iff.mpr ha, sign_eq_one_iff.mpr hb] at h1; cases h1
        · have h1 := hsy; rw [ha, sign_zero, sign_eq_neg_one_iff.mpr hb] at h1; cases h1
        · rw [ha, hb]
        · have h1 := hsy; rw [ha, sign_zero, sign_eq_one_iff.mpr hb] at h1; cases h1
        · have h1 := hsy; rw [sign_eq_one_iff.mpr ha, sign_eq_neg_one_iff.mpr hb] at h1; cases h1
        · have h1 := hsy; rw [sign_eq_one_iff.mpr ha, hb, sign_zero] at h1; cases h1
        · simp [inv_pos.mpr ha, inv_pos.mpr hb]
      simp only [sign_mul, hsx]
      congr 1
      change SignType.sign (-((eval (Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin 1 ↦ t) (φ t))
            (pderiv (1 : Fin 2) gξ))⁻¹)) =
        SignType.sign (-((eval y₀ (pderiv (1 : Fin 2) gξ))⁻¹))
      rw [Left.sign_neg, Left.sign_neg, hsy_inv]
    rcases lt_or_gt_of_ne (hderiv_nz t₀ ht₀).1 with hneg | hpos
    · refine Or.inr (Or.inr (strictAntiOn_of_deriv_neg hI_conv hφ_cont fun t ht ↦ ?_))
      have htI := interior_subset ht
      have hsgn := (hderiv_nz t htI).2
      rw [sign_eq_neg_one_iff.mpr hneg] at hsgn
      exact sign_eq_neg_one_iff.mp hsgn
    · refine Or.inr (Or.inl (strictMonoOn_of_deriv_pos hI_conv hφ_cont fun t ht ↦ ?_))
      have htI := interior_subset ht
      have hsgn := (hderiv_nz t htI).2
      rw [sign_eq_one_iff.mpr hpos] at hsgn
      exact sign_eq_one_iff.mp hsgn

end Remark4_3

end Papers.arxiv_2607_07180
