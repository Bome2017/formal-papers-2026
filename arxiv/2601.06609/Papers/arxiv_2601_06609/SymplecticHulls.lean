module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Kushwaha, Om Prakash, "Symplectic
   Hulls over a Non-Unital Ring", arXiv:2601.06609 (v1), https://arxiv.org/abs/2601.06609.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06609.Defs

/-!
# Symplectic Hulls of Left `E`-Linear Codes

This module formalizes Section 3 of `Symplectic_Hulls_over_a_Non-Unital_Ring.tex`
(`arXiv:2601.06609v1`, lines 158–534), together with structural helper APIs for `ECode`
submodules, `κ`-lifted matrices, symplectic minimum distance, and binary symplectic parity-check
matrices used downstream.

## Main declarations

* Structural `ECode` helper APIs: `ECode.resCode_mono`, `ECode.torCode_mono`,
  `ECode.le_iff_resCode_le_and_torCode_le`, `ECode.isFree_bot`, `ECode.isFree_top`,
  `ECode.isFree_ofSubmodules`, `ECode.natCard_of_isFree`,
  `generatedBy_kappaLiftMatrix_resCode`, `generatedBy_kappaLiftMatrix_torCode`,
  `isFree_generatedBy_kappaLiftMatrix`, `resDim_generatedBy_kappaLiftMatrix`,
  `eRank_generatedBy_kappaLiftMatrix`, `ECode.IsFree.isGeneratorMatrix_kappaLiftMatrix`,
  `ECode.eSympMinDist_eq_symplecticMinDist_torCode`,
  `ECode.IsFree.eSympMinDist_eq_symplecticMinDist_resCode`, `IsBinSympParityCheckMatrix`,
  `isSympParityCheckMatrix_kappaLiftMatrix_iff`.
* `ζ`-adic decomposition (`Thm1c`): `thm1c_kappa_subset`, `thm1c_zeta_subset`, `thm1c_directSum`.
* Symplectic duals, freeness, biduality, and niceness (`Thm1b`, `Cor3`, Theorem 3.3 L221 + sharp
  repair, `Thm4e`, `Thm3b`, `Thm3c`, Theorems L370 & L381): `ECode.resCode_leftSympDual`,
  `ECode.torCode_leftSympDual`, `ECode.resCode_rightSympDual`, `ECode.torCode_rightSympDual`,
  `ECode.resCode_sympDual`, `ECode.torCode_sympDual`, `ECode.leftSympDual_isFree`,
  `ECode.isFree_sympDual_iff`, `ECode.isFree_rightSympDual_iff`, `ECode.sympDual_sympDual`,
  `ECode.isLeftSympNice_iff_isFree`, `ECode.isRightSympNice_iff_resCode_eq_bot`,
  `ECode.isSympNice`.
* Symplectic hulls, generator matrices, and hull rank (`Thm2`, `Cor1`, Theorem L393, `Thm3a`,
  Example L433, Theorem L455, `thm1a`, `thm3`): `ECode.resCode_sympHull`,
  `ECode.torCode_sympHull`, `ECode.IsFree.sympHull_isFree`,
  `ECode.IsFree.sympHull_isGeneratorMatrix`,
  `ECode.IsFree.eRank_sympHull_eq_finrank_symplecticHull`, `example_rightSympHull_not_isFree`.
* Symplectic duals of sums and refutations (`Thm15`, `Thm16` L508, Corollary 3 L528):
  `ECode.sympDual_sup`, `ECode.leftSympDual_sup`, `ECode.rightSympDual_sup`,
  `thm16_counterexample`, `not_thm16_sum_sympHull_rank`, `not_cor_sum_isSympLCD`,
  `thm16_hypotheses_nonvacuous`, `cor_sum_isSympLCD_hypotheses_nonvacuous`.

## Formalization Notes

* **Theorem 3.3 (lines 221–223)**: the paper claims `C.rightSympDual` is never free; in
  fact `(⊥ : ECode ι).rightSympDual = ⊤` is free (`rightSympDual_isFree_bot_counterexample`),
  and the sharp characterization is
  `ECode.isFree_rightSympDual_iff : C.rightSympDual.IsFree ↔ C = ⊥`.
* **Theorem 3.16 (`Thm16`, lines 508–510) and Corollary 3 (lines 528–530)**: both statements are
  false under all stated hypotheses (`not_thm16_sum_sympHull_rank`, `not_cor_sum_isSympLCD`), as
  witnessed by the two `[4, 2]` free symplectic LCD codes in `thm16_counterexample`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_06609

open Matrix

/-! ### 1. Structural helper APIs for `ECode`, `κ`-lifts, and symplectic distance -/

namespace ECode

section OrderAndFreeness

variable {ι : Type*}

/-- Taking residue codes is monotone with respect to code inclusion. -/
theorem resCode_mono {C D : ECode ι} (h : C ≤ D) : C.resCode ≤ D.resCode := by
  rintro u hu
  rw [mem_resCode] at hu ⊢
  obtain ⟨w, hw, rfl⟩ := hu
  exact ⟨w, h hw, rfl⟩

/-- Taking torsion codes is monotone with respect to code inclusion. -/
theorem torCode_mono {C D : ECode ι} (h : C ≤ D) : C.torCode ≤ D.torCode := by
  intro v hv
  rw [mem_torCode] at hv ⊢
  exact h hv

/-- Inclusion of `E`-linear codes is equivalent to inclusion of both residue and torsion
codes. -/
theorem le_iff_resCode_le_and_torCode_le {C D : ECode ι} :
    C ≤ D ↔ C.resCode ≤ D.resCode ∧ C.torCode ≤ D.torCode := by
  refine ⟨fun h ↦ ⟨resCode_mono h, torCode_mono h⟩, fun ⟨hres, htor⟩ w hw ↦ ?_⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_iff_exists_res_tor.mp hw
  exact mem_iff_exists_res_tor.mpr ⟨u, hres hu, v, htor hv, rfl⟩

/-- A code has trivial torsion code if and only if it is the zero code. -/
theorem torCode_eq_bot_iff {C : ECode ι} : C.torCode = ⊥ ↔ C = ⊥ := by
  constructor
  · intro h
    rw [ext_resCode_torCode, resCode_bot, torCode_bot]
    exact ⟨le_bot_iff.mp (h ▸ C.resCode_le_torCode), h⟩
  · rintro rfl
    exact torCode_bot

/-- The zero code is free. -/
@[simp] theorem isFree_bot : (⊥ : ECode ι).IsFree := by
  rw [isFree_def, resCode_bot, torCode_bot]

/-- The ambient full space is free. -/
@[simp] theorem isFree_top : (⊤ : ECode ι).IsFree := by
  rw [isFree_def, resCode_top, torCode_top]

/-- A code built from `B₁ ≤ B₂` is free if and only if `B₁ = B₂`. -/
@[simp] theorem isFree_ofSubmodules
    (B₁ B₂ : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2))) (h : B₁ ≤ B₂) :
    (ofSubmodules B₁ B₂ h).IsFree ↔ B₁ = B₂ := by
  rw [isFree_def, resCode_ofSubmodules, torCode_ofSubmodules]

/-- The sum of two free codes is free. -/
theorem IsFree.sup {C D : ECode ι} (hC : C.IsFree) (hD : D.IsFree) : (C ⊔ D).IsFree := by
  rw [isFree_def, resCode_sup, torCode_sup, (isFree_def C).mp hC, (isFree_def D).mp hD]

/-- The intersection of two free codes is free. -/
theorem IsFree.inf {C D : ECode ι} (hC : C.IsFree) (hD : D.IsFree) : (C ⊓ D).IsFree := by
  rw [isFree_def, resCode_inf, torCode_inf, (isFree_def C).mp hC, (isFree_def D).mp hD]

/-- The zero code has residue dimension `0`. -/
@[simp] theorem resDim_bot : (⊥ : ECode ι).resDim = 0 := by
  rw [resDim_def, resCode_bot, finrank_bot]

/-- The zero code has rank `0`. -/
@[simp] theorem eRank_bot [Finite ι] : (⊥ : ECode ι).eRank = 0 := by
  rw [isFree_bot.eRank_eq_resDim, resDim_bot]

/-- A finite-length free `E`-linear code has cardinality `2 ^ (2 * C.resDim)`. -/
theorem natCard_of_isFree [Finite ι] {C : ECode ι} (hC : C.IsFree) :
    Nat.card C = 2 ^ (2 * C.resDim) := by
  rw [natCard_eCode, (isFree_iff_torExcessDim_eq_zero C).mp hC, add_zero]

/-- A finite-length free `E`-linear code has cardinality `4 ^ C.eRank`. -/
theorem IsFree.natCard_eq_four_pow_eRank [Finite ι] {C : ECode ι} (hC : C.IsFree) :
    Nat.card C = 4 ^ C.eRank := by
  rw [natCard_of_isFree hC, hC.eRank_eq_resDim, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]

end OrderAndFreeness

section SymplecticMinDist

variable {ι : Type*} [Fintype ι]

private theorem symplecticWeight_piWord_le (w : (ι → ERing) × (ι → ERing)) :
    TauCeti.symplecticWeight (piWord w) ≤ eSympWeight w := by
  rw [TauCeti.symplecticWeight_def, eSympWeight_def, hammingNorm, hammingNorm]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hi ⊢
  intro h
  have h1 : w.1 i = 0 := congrArg Prod.fst h
  have h2 : w.2 i = 0 := congrArg Prod.snd h
  exact hi (Prod.ext (by simp [h1]) (by simp [h2]))

private theorem symplecticWeight_torWord_le (w : (ι → ERing) × (ι → ERing)) :
    TauCeti.symplecticWeight (torWord w) ≤ eSympWeight w := by
  rw [TauCeti.symplecticWeight_def, eSympWeight_def, hammingNorm, hammingNorm]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hi ⊢
  intro h
  have h1 : w.1 i = 0 := congrArg Prod.fst h
  have h2 : w.2 i = 0 := congrArg Prod.snd h
  exact hi (Prod.ext (by simp [h1]) (by simp [h2]))

/-- The minimum symplectic distance of any `E`-linear code equals the binary symplectic
minimum distance of its torsion code. -/
theorem eSympMinDist_eq_symplecticMinDist_torCode (C : ECode ι) :
    C.eSympMinDist = CodingTheory.symplecticMinDist C.torCode := by
  by_cases hC : C = ⊥
  · subst hC
    rw [eSympMinDist_bot, torCode_bot, CodingTheory.symplecticMinDist_bot]
  · have htor : C.torCode ≠ ⊥ := fun hbot ↦ hC (torCode_eq_bot_iff.mp hbot)
    refine le_antisymm ?_ ?_
    · obtain ⟨u, hu, hu0, hud⟩ :=
        CodingTheory.exists_symplecticWeight_eq_symplecticMinDist htor
      rw [← hud, ← eSympWeight_f2WordToE ERing.zeta_ne_zero u]
      refine C.eSympMinDist_le (mem_torCode.mp hu) fun h0 ↦ hu0 ?_
      exact f2WordToE_inj ERing.zeta_ne_zero (h0.trans (f2WordToE_zero_right ERing.zeta).symm)
    · obtain ⟨w, hw, hw0, hwd⟩ := C.exists_eSympWeight_eq_eSympMinDist hC
      rw [← hwd]
      by_cases hpi : piWord w = 0
      · have htw0 : torWord w ≠ 0 := by
          intro htw
          apply hw0
          rw [eq_f2WordToE_kappa_add_zeta w, hpi, htw]
          simp
        have htw_mem : torWord w ∈ C.torCode := by
          rw [mem_torCode]
          have heq := eq_f2WordToE_kappa_add_zeta w
          rw [hpi, f2WordToE_zero_right, zero_add] at heq
          rwa [← heq]
        exact (CodingTheory.symplecticMinDist_le htw_mem htw0).trans
          (symplecticWeight_torWord_le w)
      · have hpi_mem : piWord w ∈ C.torCode :=
          C.resCode_le_torCode (mem_resCode.mpr ⟨w, hw, rfl⟩)
        exact (CodingTheory.symplecticMinDist_le hpi_mem hpi).trans
          (symplecticWeight_piWord_le w)

/-- The minimum symplectic distance of a free `E`-linear code equals the binary symplectic
minimum distance of its residue code. -/
theorem IsFree.eSympMinDist_eq_symplecticMinDist_resCode {C : ECode ι} (hfree : C.IsFree) :
    C.eSympMinDist = CodingTheory.symplecticMinDist C.resCode := by
  rw [C.eSympMinDist_eq_symplecticMinDist_torCode, ← (isFree_def C).mp hfree]

end SymplecticMinDist

end ECode

section KappaLiftMatrices

variable {ι : Type*}

/-- Residue code of the code generated by a `κ`-lifted binary matrix. -/
@[simp] theorem generatedBy_kappaLiftMatrix_resCode {ρ : Type*} [Fintype ρ]
    (G₀ : Matrix ρ (ι ⊕ ι) (ZMod 2)) :
    (generatedBy (kappaLiftMatrix G₀)).resCode =
      G₀.generatedBy.comap (CodingTheory.sumProdEquiv (ZMod 2) ι).toLinearMap := by
  rw [generatedBy_kappaLiftMatrix, ECode.resCode_ofSubmodules]

/-- Torsion code of the code generated by a `κ`-lifted binary matrix. -/
@[simp] theorem generatedBy_kappaLiftMatrix_torCode {ρ : Type*} [Fintype ρ]
    (G₀ : Matrix ρ (ι ⊕ ι) (ZMod 2)) :
    (generatedBy (kappaLiftMatrix G₀)).torCode =
      G₀.generatedBy.comap (CodingTheory.sumProdEquiv (ZMod 2) ι).toLinearMap := by
  rw [generatedBy_kappaLiftMatrix, ECode.torCode_ofSubmodules]

/-- Any code generated by a `κ`-lifted binary matrix is free. -/
@[simp] theorem isFree_generatedBy_kappaLiftMatrix {ρ : Type*}
    (G₀ : Matrix ρ (ι ⊕ ι) (ZMod 2)) :
    (generatedBy (kappaLiftMatrix G₀)).IsFree := by
  let e := CodingTheory.sumProdEquiv (ZMod 2) ι
  let row₀ : ρ → (ι → ZMod 2) × (ι → ZMod 2) := fun r ↦ e.symm (G₀.row r)
  let B : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2)) :=
    Submodule.span (ZMod 2) (Set.range row₀)
  have hrow_eq : ∀ r : ρ,
      (fun i ↦ kappaLiftMatrix G₀ r (.inl i), fun i ↦ kappaLiftMatrix G₀ r (.inr i)) =
        f2WordToE ERing.kappa (row₀ r) := fun r ↦ by
    ext i <;> simp [row₀, e]
  have hgen : generatedBy (kappaLiftMatrix G₀) = ECode.ofSubmodules B B le_rfl := by
    refine le_antisymm ?_ ?_
    · rw [generatedBy_def, eSpan_le]
      rintro _ ⟨r, rfl⟩
      dsimp only
      rw [hrow_eq r, SetLike.mem_coe, ECode.mem_ofSubmodules,
        piWord_f2WordToE_kappa, torWord_f2WordToE_kappa]
      exact ⟨Submodule.subset_span ⟨r, rfl⟩, B.zero_mem⟩
    · intro w hw
      rw [ECode.mem_ofSubmodules] at hw
      have hmem : ∀ u ∈ B, f2WordToE ERing.kappa u ∈ generatedBy (kappaLiftMatrix G₀) := by
        intro u hu
        refine Submodule.span_induction (p := fun x _ ↦
            f2WordToE ERing.kappa x ∈ generatedBy (kappaLiftMatrix G₀))
          ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨r, rfl⟩
          rw [← hrow_eq r, generatedBy_def]
          exact subset_eSpan _ ⟨r, rfl⟩
        · simp [zero_mem]
        · intro x y _ _ hx hy
          rw [f2WordToE_add]
          exact add_mem hx hy
        · intro c x _ hx
          rw [f2WordToE_smul]
          exact (generatedBy (kappaLiftMatrix G₀)).zmod_smul_mem c hx
      have hk := hmem (piWord w) hw.1
      have hz : f2WordToE ERing.zeta (torWord w) ∈ generatedBy (kappaLiftMatrix G₀) := by
        have hsm := (generatedBy (kappaLiftMatrix G₀)).eSmul_mem ERing.zeta (hmem _ hw.2)
        simpa [zeta_eSmul, piWord_f2WordToE_kappa] using hsm
      rw [eq_f2WordToE_kappa_add_zeta w]
      exact add_mem hk hz
  rw [hgen, ECode.isFree_ofSubmodules]

/-- The residue dimension of `generatedBy (kappaLiftMatrix G₀)` equals the rank of `G₀`. -/
theorem resDim_generatedBy_kappaLiftMatrix {ρ : Type*} [Finite ρ] [Fintype ι]
    (G₀ : Matrix ρ (ι ⊕ ι) (ZMod 2)) :
    (generatedBy (kappaLiftMatrix G₀)).resDim = G₀.rank := by
  cases nonempty_fintype ρ
  let e := CodingTheory.sumProdEquiv (ZMod 2) ι
  have hmap : (G₀.generatedBy.comap e.toLinearMap).map e.toLinearMap = G₀.generatedBy :=
    Submodule.map_comap_eq_of_surjective e.surjective G₀.generatedBy
  rw [ECode.resDim_def, generatedBy_kappaLiftMatrix_resCode,
    ← LinearEquiv.finrank_map_eq e (G₀.generatedBy.comap e.toLinearMap)]
  change Module.finrank (ZMod 2) ((G₀.generatedBy.comap e.toLinearMap).map e.toLinearMap) =
    G₀.rank
  rw [hmap, Matrix.finrank_generatedBy]

/-- The rank of `generatedBy (kappaLiftMatrix G₀)` equals the rank of `G₀`. -/
theorem eRank_generatedBy_kappaLiftMatrix {ρ : Type*} [Finite ρ] [Fintype ι]
    (G₀ : Matrix ρ (ι ⊕ ι) (ZMod 2)) :
    (generatedBy (kappaLiftMatrix G₀)).eRank = G₀.rank := by
  rw [(isFree_generatedBy_kappaLiftMatrix G₀).eRank_eq_resDim,
    resDim_generatedBy_kappaLiftMatrix]

/-- If `C` is free and `G₀` generates `C.resCode`, then `κ • G₀` is a generator matrix of `C`. -/
theorem ECode.IsFree.isGeneratorMatrix_kappaLiftMatrix {ρ : Type*} [Fintype ρ]
    {C : ECode ι} (hfree : C.IsFree) {G₀ : Matrix ρ (ι ⊕ ι) (ZMod 2)}
    (hG₀ : C.resCode.map (CodingTheory.sumProdEquiv (ZMod 2) ι).toLinearMap = G₀.generatedBy) :
    C.IsGeneratorMatrix (kappaLiftMatrix G₀) := by
  let e := CodingTheory.sumProdEquiv (ZMod 2) ι
  have hB : G₀.generatedBy.comap e.toLinearMap = C.resCode := by
    rw [← hG₀, Submodule.comap_map_eq_of_injective e.injective]
  rw [ECode.isGeneratorMatrix_def, generatedBy_kappaLiftMatrix, ECode.ext_resCode_torCode,
    ECode.resCode_ofSubmodules, ECode.torCode_ofSubmodules]
  exact ⟨hB, hB.trans ((ECode.isFree_def C).mp hfree)⟩

/-- Binary symplectic parity-check matrix predicate on phase-space submodules. -/
def IsBinSympParityCheckMatrix {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (B : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2)))
    (H₀ : Matrix ρ (ι ⊕ ι) (ZMod 2)) : Prop :=
  (TauCeti.symplecticDual B).map (CodingTheory.sumProdEquiv (ZMod 2) ι).toLinearMap =
    H₀.generatedBy

/-- Definitional unfolding of `IsBinSympParityCheckMatrix`. -/
theorem isBinSympParityCheckMatrix_def {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (B : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2)))
    (H₀ : Matrix ρ (ι ⊕ ι) (ZMod 2)) :
    IsBinSympParityCheckMatrix B H₀ ↔
      (TauCeti.symplecticDual B).map (CodingTheory.sumProdEquiv (ZMod 2) ι).toLinearMap =
        H₀.generatedBy :=
  Iff.rfl

end KappaLiftMatrices

/-! ### 2. `ζ`-adic decomposition and left, right, and two-sided symplectic duals -/

section Thm1c

variable {ι : Type*}

/-- The `κ`-lift of the residue code is contained in `C`. -/
theorem thm1c_kappa_subset (C : ECode ι) :
    f2WordToE ERing.kappa '' (C.resCode : Set ((ι → ZMod 2) × (ι → ZMod 2))) ⊆ C := by
  rintro _ ⟨u, hu, rfl⟩
  exact ECode.f2WordToE_kappa_mem hu

/-- The `ζ`-lift of the torsion code is contained in `C`. -/
theorem thm1c_zeta_subset (C : ECode ι) :
    f2WordToE ERing.zeta '' (C.torCode : Set ((ι → ZMod 2) × (ι → ZMod 2))) ⊆ C := by
  rintro _ ⟨v, hv, rfl⟩
  exact ECode.mem_torCode.mp hv

/-- Every `E`-linear code splits uniquely as the `ζ`-adic direct sum `κ C_Res ⊕ ζ C_Tor`. -/
theorem thm1c_directSum (C : ECode ι) :
    C = ECode.ofSubmodules C.resCode C.torCode C.resCode_le_torCode ∧
      ∀ w ∈ C, ∃! p : C.resCode × C.torCode,
        w = f2WordToE ERing.kappa p.1 + f2WordToE ERing.zeta p.2 :=
  ⟨C.eq_ofSubmodules, fun _ hw ↦ C.existsUnique_res_tor_of_mem hw⟩

end Thm1c

namespace ECode

section SymplecticDuals

variable {ι : Type*} [Fintype ι]

/-- The residue code of the left symplectic dual is the binary symplectic dual of `C.resCode`. -/
@[simp] theorem resCode_leftSympDual (C : ECode ι) :
    C.leftSympDual.resCode = TauCeti.symplecticDual C.resCode := by
  ext u
  rw [← f2WordToE_kappa_mem_iff, mem_leftSympDual, TauCeti.mem_symplecticDual]
  constructor
  · intro h u' hu'
    obtain ⟨w, hw, rfl⟩ := mem_resCode.mp hu'
    have h0 := h w hw
    rw [eSympInner_eq_zero_iff, piWord_f2WordToE_kappa] at h0
    exact (TauCeti.isRefl_symplecticForm u (piWord w)) h0.1
  · intro h w hw
    rw [eSympInner_eq_zero_iff, piWord_f2WordToE_kappa, torWord_f2WordToE_kappa,
      LinearMap.BilinForm.zero_left]
    exact ⟨(TauCeti.isRefl_symplecticForm (piWord w) u)
      (h (piWord w) (mem_resCode.mpr ⟨w, hw, rfl⟩)), rfl⟩

/-- The torsion code of the left symplectic dual is the binary symplectic dual of `C.resCode`. -/
@[simp] theorem torCode_leftSympDual (C : ECode ι) :
    C.leftSympDual.torCode = TauCeti.symplecticDual C.resCode := by
  ext v
  rw [mem_torCode, mem_leftSympDual, TauCeti.mem_symplecticDual]
  constructor
  · intro h u' hu'
    obtain ⟨w, hw, rfl⟩ := mem_resCode.mp hu'
    have h0 := h w hw
    rw [eSympInner_eq_zero_iff, torWord_f2WordToE_zeta] at h0
    exact (TauCeti.isRefl_symplecticForm v (piWord w)) h0.2
  · intro h w hw
    rw [eSympInner_eq_zero_iff, piWord_f2WordToE_zeta, torWord_f2WordToE_zeta,
      LinearMap.BilinForm.zero_left]
    exact ⟨rfl, (TauCeti.isRefl_symplecticForm (piWord w) v)
      (h (piWord w) (mem_resCode.mpr ⟨w, hw, rfl⟩))⟩

/-- The residue code of the right symplectic dual is the binary symplectic dual of `C.torCode`. -/
@[simp] theorem resCode_rightSympDual (C : ECode ι) :
    C.rightSympDual.resCode = TauCeti.symplecticDual C.torCode := by
  ext u
  rw [← f2WordToE_kappa_mem_iff, mem_rightSympDual, TauCeti.mem_symplecticDual]
  constructor
  · intro h v hv
    have h0 := h (f2WordToE ERing.zeta v) (mem_torCode.mp hv)
    rw [eSympInner_eq_zero_iff, torWord_f2WordToE_zeta, piWord_f2WordToE_kappa] at h0
    exact h0.2
  · intro h w hw
    rw [eSympInner_eq_zero_iff, piWord_f2WordToE_kappa]
    have hpi : piWord w ∈ C.torCode := C.resCode_le_torCode (mem_resCode.mpr ⟨w, hw, rfl⟩)
    have htor : torWord w ∈ C.torCode := by
      have hw' := eq_f2WordToE_kappa_add_zeta w
      rw [mem_torCode]
      have hd := sub_mem hw (f2WordToE_kappa_mem (mem_resCode.mpr ⟨w, hw, rfl⟩))
      have heq : f2WordToE ERing.zeta (torWord w) = w - f2WordToE ERing.kappa (piWord w) := by
        rw [eq_sub_iff_add_eq', ← hw']
      rwa [heq]
    exact ⟨h _ hpi, h _ htor⟩

/-- The torsion code of the right symplectic dual is the whole binary phase space. -/
@[simp] theorem torCode_rightSympDual (C : ECode ι) :
    C.rightSympDual.torCode = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [mem_torCode, mem_rightSympDual]
  intro w _
  rw [eSympInner_eq_zero_iff, piWord_f2WordToE_zeta, map_zero, map_zero]
  exact ⟨rfl, rfl⟩

/-- The residue code of the two-sided symplectic dual is the binary symplectic dual of
`C.torCode`. -/
@[simp] theorem resCode_sympDual (C : ECode ι) :
    C.sympDual.resCode = TauCeti.symplecticDual C.torCode := by
  rw [sympDual_def, resCode_inf, resCode_leftSympDual, resCode_rightSympDual]
  exact inf_of_le_right (CodingTheory.symplecticDual_antitone C.resCode_le_torCode)

/-- The torsion code of the two-sided symplectic dual is the binary symplectic dual of
`C.resCode`. -/
@[simp] theorem torCode_sympDual (C : ECode ι) :
    C.sympDual.torCode = TauCeti.symplecticDual C.resCode := by
  rw [sympDual_def, torCode_inf, torCode_leftSympDual, torCode_rightSympDual, inf_top_eq]

/-- Direct-sum representation of `C.leftSympDual`. -/
theorem leftSympDual_eq_ofSubmodules (C : ECode ι) :
    C.leftSympDual =
      ofSubmodules (TauCeti.symplecticDual C.resCode)
        (TauCeti.symplecticDual C.resCode) le_rfl := by
  rw [ext_resCode_torCode, resCode_ofSubmodules, torCode_ofSubmodules]
  exact ⟨resCode_leftSympDual C, torCode_leftSympDual C⟩

/-- Direct-sum representation of `C.rightSympDual`. -/
theorem rightSympDual_eq_ofSubmodules (C : ECode ι) :
    C.rightSympDual = ofSubmodules (TauCeti.symplecticDual C.torCode) ⊤ le_top := by
  rw [ext_resCode_torCode, resCode_ofSubmodules, torCode_ofSubmodules]
  exact ⟨resCode_rightSympDual C, torCode_rightSympDual C⟩

/-- Direct-sum representation of `C.sympDual`. -/
theorem sympDual_eq_ofSubmodules (C : ECode ι) :
    C.sympDual =
      ofSubmodules (TauCeti.symplecticDual C.torCode) (TauCeti.symplecticDual C.resCode)
        (CodingTheory.symplecticDual_antitone C.resCode_le_torCode) := by
  rw [ext_resCode_torCode, resCode_ofSubmodules, torCode_ofSubmodules]
  exact ⟨resCode_sympDual C, torCode_sympDual C⟩

/-- Coordinatewise characterization of membership in `C.leftSympDual`. -/
theorem mem_leftSympDual_iff_piWord_torWord (C : ECode ι) {w : (ι → ERing) × (ι → ERing)} :
    w ∈ C.leftSympDual ↔
      piWord w ∈ TauCeti.symplecticDual C.resCode ∧
        torWord w ∈ TauCeti.symplecticDual C.resCode := by
  rw [leftSympDual_eq_ofSubmodules, mem_ofSubmodules]

/-- Coordinatewise characterization of membership in `C.rightSympDual`. -/
theorem mem_rightSympDual_iff_piWord (C : ECode ι) {w : (ι → ERing) × (ι → ERing)} :
    w ∈ C.rightSympDual ↔ piWord w ∈ TauCeti.symplecticDual C.torCode := by
  rw [rightSympDual_eq_ofSubmodules, mem_ofSubmodules]
  exact and_iff_left Submodule.mem_top

/-- Coordinatewise characterization of membership in `C.sympDual`. -/
theorem mem_sympDual_iff_piWord_torWord (C : ECode ι) {w : (ι → ERing) × (ι → ERing)} :
    w ∈ C.sympDual ↔
      piWord w ∈ TauCeti.symplecticDual C.torCode ∧
        torWord w ∈ TauCeti.symplecticDual C.resCode := by
  rw [sympDual_eq_ofSubmodules, mem_ofSubmodules]

/-- The left symplectic dual of any `E`-linear code is always free. -/
@[simp] theorem leftSympDual_isFree (C : ECode ι) : C.leftSympDual.IsFree := by
  rw [isFree_def, resCode_leftSympDual, torCode_leftSympDual]

/-- The two-sided symplectic dual of `C` is free if and only if `C` is free. -/
@[simp] theorem isFree_sympDual_iff (C : ECode ι) : C.sympDual.IsFree ↔ C.IsFree := by
  rw [isFree_def, resCode_sympDual, torCode_sympDual,
    CodingTheory.symplecticDual_injective.eq_iff, isFree_def, eq_comm]

/-- The two-sided symplectic dual of a free code is free. -/
theorem IsFree.sympDual {C : ECode ι} (hC : C.IsFree) : C.sympDual.IsFree :=
  (isFree_sympDual_iff C).mpr hC

/-- Sharp characterization of freeness of `C.rightSympDual`: it is free if and only if
`C = ⊥`. -/
theorem isFree_rightSympDual_iff (C : ECode ι) : C.rightSympDual.IsFree ↔ C = ⊥ := by
  rw [isFree_def, resCode_rightSympDual, torCode_rightSympDual,
    ← CodingTheory.symplecticDual_bot, CodingTheory.symplecticDual_injective.eq_iff,
    torCode_eq_bot_iff]

/-- The right symplectic dual of any nonzero `E`-linear code is not free. -/
theorem not_isFree_rightSympDual_of_ne_bot {C : ECode ι} (hC : C ≠ ⊥) :
    ¬ C.rightSympDual.IsFree := by
  rwa [isFree_rightSympDual_iff]

end SymplecticDuals

end ECode

/-- Counterexample showing that `(⊥ : ECode ι).rightSympDual` is free (and equals `⊤`). -/
theorem rightSympDual_isFree_bot_counterexample {ι : Type*} [Fintype ι] :
    (⊥ : ECode ι).rightSympDual.IsFree ∧ (⊥ : ECode ι).rightSympDual = ⊤ := by
  refine ⟨(ECode.isFree_rightSympDual_iff (⊥ : ECode ι)).mpr rfl, ?_⟩
  rw [ECode.ext_resCode_torCode, ECode.resCode_rightSympDual, ECode.torCode_rightSympDual,
    ECode.torCode_bot, CodingTheory.symplecticDual_bot, ECode.resCode_top, ECode.torCode_top]
  exact ⟨rfl, rfl⟩

/-- Concrete `Fin 1` counterexample showing that the right symplectic dual can be free. -/
theorem rightSympDual_isFree_fin1_counterexample :
    ∃ C : ECode (Fin 1), C.rightSympDual.IsFree :=
  ⟨⊥, (rightSympDual_isFree_bot_counterexample (ι := Fin 1)).1⟩

/-- Lifting a binary parity-check matrix `H₀` of `C.resCode` by `κ` gives a symplectic
parity-check matrix of `C` when `C` is free. -/
theorem isSympParityCheckMatrix_kappaLiftMatrix_iff {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    {C : ECode ι} (hfree : C.IsFree) (H₀ : Matrix ρ (ι ⊕ ι) (ZMod 2)) :
    C.IsSympParityCheckMatrix (kappaLiftMatrix H₀) ↔
      IsBinSympParityCheckMatrix C.resCode H₀ := by
  let e := CodingTheory.sumProdEquiv (ZMod 2) ι
  rw [ECode.isSympParityCheckMatrix_iff, generatedBy_kappaLiftMatrix,
    isBinSympParityCheckMatrix_def, ECode.ext_resCode_torCode,
    ECode.resCode_ofSubmodules, ECode.torCode_ofSubmodules,
    ECode.resCode_sympDual, ECode.torCode_sympDual, ← (ECode.isFree_def C).mp hfree, and_self]
  exact ⟨fun h ↦ by rw [← h, Submodule.map_comap_eq_of_surjective e.surjective],
    fun h ↦ by rw [← h, Submodule.comap_map_eq_of_injective e.injective]⟩

/-- For a free code `C`, `κ • H₀` is a symplectic parity-check matrix of `C` whenever `H₀` is a
binary symplectic parity-check matrix of `C.resCode`. -/
theorem ECode.IsFree.isSympParityCheckMatrix_kappaLiftMatrix {ι ρ : Type*} [Fintype ι]
    [Fintype ρ] {C : ECode ι} (hfree : C.IsFree) {H₀ : Matrix ρ (ι ⊕ ι) (ZMod 2)}
    (hH₀ : IsBinSympParityCheckMatrix C.resCode H₀) :
    C.IsSympParityCheckMatrix (kappaLiftMatrix H₀) :=
  (isSympParityCheckMatrix_kappaLiftMatrix_iff hfree H₀).mpr hH₀

namespace ECode

section BidualsAndNiceness

variable {ι : Type*} [Fintype ι]

/-- Double left symplectic duality recovers any free `E`-linear code. -/
theorem IsFree.leftSympDual_leftSympDual {C : ECode ι} (hfree : C.IsFree) :
    C.leftSympDual.leftSympDual = C := by
  rw [ext_resCode_torCode, resCode_leftSympDual, resCode_leftSympDual,
    torCode_leftSympDual, resCode_leftSympDual, TauCeti.symplecticDual_symplecticDual]
  exact ⟨rfl, (isFree_def C).mp hfree⟩

/-- Double right symplectic duality recovers `C` when `C.resCode = ⊥` and `C.torCode = ⊤`. -/
theorem rightSympDual_rightSympDual_of_res_bot_tor_top {C : ECode ι}
    (hres : C.resCode = ⊥) (htor : C.torCode = ⊤) :
    C.rightSympDual.rightSympDual = C := by
  rw [ext_resCode_torCode, resCode_rightSympDual, torCode_rightSympDual,
    torCode_rightSympDual, CodingTheory.symplecticDual_top, hres, htor]
  exact ⟨rfl, rfl⟩

/-- Double two-sided symplectic duality recovers every `E`-linear code. -/
@[simp] theorem sympDual_sympDual (C : ECode ι) : C.sympDual.sympDual = C := by
  rw [ext_resCode_torCode, resCode_sympDual, torCode_sympDual, torCode_sympDual,
    resCode_sympDual, TauCeti.symplecticDual_symplecticDual,
    TauCeti.symplecticDual_symplecticDual]
  exact ⟨rfl, rfl⟩

/-- Cardinality product formula for a code and its left symplectic dual:
`|C| * |C^{⊥_{S_L}}| = 4 ^ (2 |ι|) * 2 ^ k₂`. -/
theorem natCard_mul_natCard_leftSympDual (C : ECode ι) :
    Nat.card C * Nat.card C.leftSympDual = 4 ^ (2 * Fintype.card ι) * 2 ^ C.torExcessDim := by
  have hsum := CodingTheory.finrank_add_finrank_symplecticDual C.resCode
  rw [← resDim_def] at hsum
  have hl : C.leftSympDual.resDim =
      Module.finrank (ZMod 2) (TauCeti.symplecticDual C.resCode) := by
    rw [resDim_def, resCode_leftSympDual]
  rw [natCard_eCode C, natCard_of_isFree C.leftSympDual_isFree, ← pow_add]
  have hexp :
      2 * C.resDim + C.torExcessDim + 2 * C.leftSympDual.resDim =
        2 * (2 * Fintype.card ι) + C.torExcessDim := by
    omega
  rw [hexp, pow_add, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]

/-- A code is left symplectic nice if and only if it is free. -/
theorem isLeftSympNice_iff_isFree (C : ECode ι) : C.IsLeftSympNice ↔ C.IsFree := by
  rw [isLeftSympNice_def, natCard_mul_natCard_leftSympDual, isFree_iff_torExcessDim_eq_zero]
  have hpos : 0 < 4 ^ (2 * Fintype.card ι) := by positivity
  constructor
  · intro h
    have hmul : 4 ^ (2 * Fintype.card ι) * 2 ^ C.torExcessDim =
        4 ^ (2 * Fintype.card ι) * 1 := by simpa using h
    have hpow := Nat.eq_of_mul_eq_mul_left hpos hmul
    by_contra hne
    have hgt : 1 < 2 ^ C.torExcessDim :=
      Nat.one_lt_pow hne (by decide)
    omega
  · intro h
    rw [h, pow_zero, mul_one]

/-- Left and two-sided symplectic duals coincide if and only if `C` is free. -/
theorem leftSympDual_eq_sympDual_iff_isFree (C : ECode ι) :
    C.leftSympDual = C.sympDual ↔ C.IsFree := by
  rw [ext_resCode_torCode, resCode_leftSympDual, torCode_leftSympDual, resCode_sympDual,
    torCode_sympDual, isFree_def]
  exact ⟨fun ⟨h1, _⟩ ↦ CodingTheory.symplecticDual_injective h1,
    fun h ↦ ⟨congrArg TauCeti.symplecticDual h, rfl⟩⟩

/-- Left and two-sided symplectic duals coincide if and only if `C` is left symplectic nice. -/
theorem leftSympDual_eq_sympDual_iff_isLeftSympNice (C : ECode ι) :
    C.leftSympDual = C.sympDual ↔ C.IsLeftSympNice := by
  rw [leftSympDual_eq_sympDual_iff_isFree, isLeftSympNice_iff_isFree]

/-- Cardinality product formula for a code and its right symplectic dual:
`|C| * |C^{⊥_{S_R}}| = 4 ^ (2 |ι|) * 2 ^ k₁`. -/
theorem natCard_mul_natCard_rightSympDual (C : ECode ι) :
    Nat.card C * Nat.card C.rightSympDual = 4 ^ (2 * Fintype.card ι) * 2 ^ C.resDim := by
  have htor_le := Submodule.finrank_mono C.resCode_le_torCode
  rw [← resDim_def] at htor_le
  have hsum := CodingTheory.finrank_add_finrank_symplecticDual C.torCode
  have htop : Module.finrank (ZMod 2) ((⊤ : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2)))) =
      2 * Fintype.card ι := by
    rw [finrank_top, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, two_mul]
  have hcard2 : Nat.card (ZMod 2) = 2 := by simp
  have hR : Nat.card C.rightSympDual =
      2 ^ (C.rightSympDual.resDim + Module.finrank (ZMod 2) C.rightSympDual.torCode) := by
    rw [Nat.card_congr C.rightSympDual.resTorEquiv.toEquiv, Nat.card_prod,
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C.rightSympDual.resCode),
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C.rightSympDual.torCode),
      hcard2, pow_add, resDim_def]
  have hrres : C.rightSympDual.resDim =
      Module.finrank (ZMod 2) (TauCeti.symplecticDual C.torCode) := by
    rw [resDim_def, resCode_rightSympDual]
  have hrtor : Module.finrank (ZMod 2) C.rightSympDual.torCode = 2 * Fintype.card ι := by
    rw [torCode_rightSympDual, htop]
  rw [natCard_eCode C, hR, ← pow_add, torExcessDim_def]
  have hexp :
      2 * C.resDim + (Module.finrank (ZMod 2) C.torCode - C.resDim) +
          (C.rightSympDual.resDim + Module.finrank (ZMod 2) C.rightSympDual.torCode) =
        2 * (2 * Fintype.card ι) + C.resDim := by
    omega
  rw [hexp, pow_add, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]

/-- A code is right symplectic nice if and only if its residue code is trivial. -/
theorem isRightSympNice_iff_resCode_eq_bot (C : ECode ι) :
    C.IsRightSympNice ↔ C.resCode = ⊥ := by
  rw [isRightSympNice_def, natCard_mul_natCard_rightSympDual]
  have hpos : 0 < 4 ^ (2 * Fintype.card ι) := by positivity
  have hdim : C.resDim = 0 ↔ C.resCode = ⊥ := by
    rw [resDim_def, Submodule.finrank_eq_zero]
  rw [← hdim]
  constructor
  · intro h
    have hmul : 4 ^ (2 * Fintype.card ι) * 2 ^ C.resDim =
        4 ^ (2 * Fintype.card ι) * 1 := by simpa using h
    have hpow := Nat.eq_of_mul_eq_mul_left hpos hmul
    by_contra hne
    have hgt : 1 < 2 ^ C.resDim := Nat.one_lt_pow hne (by decide)
    omega
  · intro h
    rw [h, pow_zero, mul_one]

/-- Right and two-sided symplectic duals coincide if and only if `C` is right symplectic nice. -/
theorem rightSympDual_eq_sympDual_iff_isRightSympNice (C : ECode ι) :
    C.rightSympDual = C.sympDual ↔ C.IsRightSympNice := by
  rw [ext_resCode_torCode, resCode_rightSympDual, torCode_rightSympDual, resCode_sympDual,
    torCode_sympDual, isRightSympNice_iff_resCode_eq_bot]
  exact ⟨fun ⟨_, h2⟩ ↦
      CodingTheory.symplecticDual_injective (h2.symm.trans CodingTheory.symplecticDual_bot.symm),
    fun h ↦ ⟨rfl, by rw [h, CodingTheory.symplecticDual_bot]⟩⟩

/-- A code is both left and right symplectic nice if and only if it is the zero code. -/
theorem isLeftSympNice_and_isRightSympNice_iff_eq_bot (C : ECode ι) :
    (C.IsLeftSympNice ∧ C.IsRightSympNice) ↔ C = ⊥ := by
  rw [isLeftSympNice_iff_isFree, isRightSympNice_iff_resCode_eq_bot, isFree_def,
    ext_resCode_torCode, resCode_bot, torCode_bot]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1.symm.trans h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans h2.symm, h1⟩

/-- A nonzero `E`-linear code cannot be both left and right symplectic nice. -/
theorem not_isLeftSympNice_and_isRightSympNice_of_ne_bot {C : ECode ι} (hC : C ≠ ⊥) :
    ¬ (C.IsLeftSympNice ∧ C.IsRightSympNice) := by
  rwa [isLeftSympNice_and_isRightSympNice_iff_eq_bot]

/-- Every `E`-linear code is two-sided symplectic nice. -/
@[simp] theorem isSympNice (C : ECode ι) : C.IsSympNice := by
  rw [isSympNice_def]
  have h1 : Nat.card C = Nat.card C.resCode * Nat.card C.torCode := by
    rw [Nat.card_congr C.resTorEquiv.toEquiv, Nat.card_prod]
  have h2 : Nat.card C.sympDual =
      Nat.card (TauCeti.symplecticDual C.torCode) *
        Nat.card (TauCeti.symplecticDual C.resCode) := by
    rw [Nat.card_congr C.sympDual.resTorEquiv.toEquiv, Nat.card_prod,
      resCode_sympDual, torCode_sympDual]
  have hres := CodingTheory.natCard_mul_natCard_symplecticDual C.resCode
  have htor := CodingTheory.natCard_mul_natCard_symplecticDual C.torCode
  have hcard2 : Nat.card (ZMod 2) = 2 := by simp
  rw [hcard2] at hres htor
  calc
    Nat.card C * Nat.card C.sympDual
        = (Nat.card C.resCode * Nat.card (TauCeti.symplecticDual C.resCode)) *
            (Nat.card C.torCode * Nat.card (TauCeti.symplecticDual C.torCode)) := by
          rw [h1, h2]; ring
    _ = 2 ^ (2 * Fintype.card ι) * 2 ^ (2 * Fintype.card ι) := by rw [hres, htor]
    _ = 4 ^ (2 * Fintype.card ι) := by
          rw [← pow_add, ← two_mul, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, mul_comm 2]

end BidualsAndNiceness

/-! ### 3. Left, right, and two-sided symplectic hulls -/

section SymplecticHulls

variable {ι : Type*} [Fintype ι]

/-- Residue code of the left symplectic hull. -/
@[simp] theorem resCode_leftSympHull (C : ECode ι) :
    C.leftSympHull.resCode = TauCeti.symplecticHull C.resCode := by
  rw [leftSympHull_def, resCode_inf, resCode_leftSympDual, TauCeti.symplecticHull_def]

/-- Torsion code of the left symplectic hull. -/
@[simp] theorem torCode_leftSympHull (C : ECode ι) :
    C.leftSympHull.torCode = TauCeti.symplecticDual C.resCode ⊓ C.torCode := by
  rw [leftSympHull_def, torCode_inf, torCode_leftSympDual, inf_comm]

/-- Residue code of the right symplectic hull. -/
@[simp] theorem resCode_rightSympHull (C : ECode ι) :
    C.rightSympHull.resCode = C.resCode ⊓ TauCeti.symplecticDual C.torCode := by
  rw [rightSympHull_def, resCode_inf, resCode_rightSympDual]

/-- Torsion code of the right symplectic hull. -/
@[simp] theorem torCode_rightSympHull (C : ECode ι) :
    C.rightSympHull.torCode = C.torCode := by
  rw [rightSympHull_def, torCode_inf, torCode_rightSympDual, inf_top_eq]

/-- Residue code of the two-sided symplectic hull. -/
@[simp] theorem resCode_sympHull (C : ECode ι) :
    C.sympHull.resCode = C.resCode ⊓ TauCeti.symplecticDual C.torCode := by
  rw [sympHull_def, resCode_inf, resCode_sympDual]

/-- Torsion code of the two-sided symplectic hull. -/
@[simp] theorem torCode_sympHull (C : ECode ι) :
    C.sympHull.torCode = TauCeti.symplecticDual C.resCode ⊓ C.torCode := by
  rw [sympHull_def, torCode_inf, torCode_sympDual, inf_comm]

/-- `(SHull(C))_Res ≤ SHull(C_Res)` for every `E`-linear code `C`. -/
theorem resCode_sympHull_le (C : ECode ι) :
    C.sympHull.resCode ≤ TauCeti.symplecticHull C.resCode := by
  rw [resCode_sympHull, TauCeti.symplecticHull_def]
  exact inf_le_inf_left _ (CodingTheory.symplecticDual_antitone C.resCode_le_torCode)

/-- `SHull(C_Tor) ≤ (SHull(C))_Tor` for every `E`-linear code `C`. -/
theorem sympHull_torCode_le (C : ECode ι) :
    TauCeti.symplecticHull C.torCode ≤ C.sympHull.torCode := by
  rw [torCode_sympHull, TauCeti.symplecticHull_def, inf_comm C.torCode]
  exact inf_le_inf_right _ (CodingTheory.symplecticDual_antitone C.resCode_le_torCode)

/-- For a free code, `(SHull(C))_Res = SHull(C_Res)`. -/
theorem IsFree.resCode_sympHull_eq {C : ECode ι} (hfree : C.IsFree) :
    C.sympHull.resCode = TauCeti.symplecticHull C.resCode := by
  rw [resCode_sympHull, ← (isFree_def C).mp hfree, TauCeti.symplecticHull_def]

/-- For a free code, `(SHull(C))_Tor = SHull(C_Tor)`. -/
theorem IsFree.torCode_sympHull_eq {C : ECode ι} (hfree : C.IsFree) :
    C.sympHull.torCode = TauCeti.symplecticHull C.torCode := by
  rw [torCode_sympHull, (isFree_def C).mp hfree, inf_comm, TauCeti.symplecticHull_def]

/-- For a free code, `LSHull(C^{⊥_{S_L}}) = LSHull(C)`. -/
theorem IsFree.leftSympHull_leftSympDual {C : ECode ι} (hfree : C.IsFree) :
    C.leftSympDual.leftSympHull = C.leftSympHull := by
  rw [leftSympHull_def, leftSympHull_def, hfree.leftSympDual_leftSympDual, inf_comm]

/-- When `C.torCode = ⊤`, `RSHull(C^{⊥_{S_R}}) = RSHull(C)`. -/
theorem rightSympHull_rightSympDual_of_tor_top {C : ECode ι} (htor : C.torCode = ⊤) :
    C.rightSympDual.rightSympHull = C.rightSympHull := by
  rw [ext_resCode_torCode, resCode_rightSympHull, resCode_rightSympDual,
    torCode_rightSympDual, CodingTheory.symplecticDual_top, inf_bot_eq,
    resCode_rightSympHull, htor, CodingTheory.symplecticDual_top, inf_bot_eq,
    torCode_rightSympHull, torCode_rightSympHull, torCode_rightSympDual, htor]
  exact ⟨rfl, rfl⟩

/-- `RSHull(C^{⊥_{S_R}}) = RSHull(C)` if and only if `C.torCode = ⊤`. -/
theorem rightSympHull_rightSympDual_iff (C : ECode ι) :
    C.rightSympDual.rightSympHull = C.rightSympHull ↔ C.torCode = ⊤ := by
  refine ⟨fun h ↦ ?_, rightSympHull_rightSympDual_of_tor_top⟩
  have ht := congrArg ECode.torCode h
  rw [torCode_rightSympHull, torCode_rightSympDual, torCode_rightSympHull] at ht
  exact ht.symm

/-- Every `E`-linear code and its two-sided symplectic dual share the same symplectic hull. -/
@[simp] theorem sympHull_sympDual (C : ECode ι) : C.sympDual.sympHull = C.sympHull := by
  rw [sympHull_def, sympHull_def, sympDual_sympDual, inf_comm]

/-- The two-sided symplectic hull of a free `E`-linear code is free. -/
theorem IsFree.sympHull_isFree {C : ECode ι} (hfree : C.IsFree) : C.sympHull.IsFree := by
  rw [isFree_def, resCode_sympHull, torCode_sympHull, (isFree_def C).mp hfree, inf_comm]

/-- For a free `E`-linear code, the left and two-sided symplectic hulls coincide. -/
theorem IsFree.leftSympHull_eq_sympHull {C : ECode ι} (hfree : C.IsFree) :
    C.leftSympHull = C.sympHull := by
  rw [leftSympHull_def, sympHull_def, (leftSympDual_eq_sympDual_iff_isFree C).mpr hfree]

/-- If `C` is free and `G₀` generates `SHull(C_Res)`, then `κ • G₀` generates `SHull(C)`. -/
theorem IsFree.sympHull_isGeneratorMatrix {ρ : Type*} [Fintype ρ] {C : ECode ι}
    (hfree : C.IsFree) {G₀ : Matrix ρ (ι ⊕ ι) (ZMod 2)}
    (hG₀ : (TauCeti.symplecticHull C.resCode).map
        (CodingTheory.sumProdEquiv (ZMod 2) ι).toLinearMap = G₀.generatedBy) :
    C.sympHull.IsGeneratorMatrix (kappaLiftMatrix G₀) := by
  refine hfree.sympHull_isFree.isGeneratorMatrix_kappaLiftMatrix ?_
  rwa [hfree.resCode_sympHull_eq]

/-- For a free `E`-linear code, `eRank(SHull(C)) = dim(SHull(C_Res))`. -/
theorem IsFree.eRank_sympHull_eq_finrank_symplecticHull {C : ECode ι} (hfree : C.IsFree) :
    C.sympHull.eRank = Module.finrank (ZMod 2) (TauCeti.symplecticHull C.resCode) := by
  rw [hfree.sympHull_isFree.eRank_eq_resDim, resDim_def, hfree.resCode_sympHull_eq]

end SymplecticHulls

end ECode

/-! ### 4. Concrete examples, sum duals, and refutations -/

private def g0C : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2) :=
  Matrix.fromCols !![1, 0; 0, 0] !![0, 0; 1, 0]

private def h0C : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2) :=
  Matrix.fromCols !![0, 1; 0, 0] !![0, 0; 0, 1]

private def g0D : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2) :=
  Matrix.fromCols !![1, 0; 0, 1] !![0, 0; 1, 0]

private theorem finSumFin2_inl0 :
    finSumFinEquiv (m := 2) (n := 2) (Sum.inl 0) = (0 : Fin 4) := by decide

private theorem finSumFin2_inl1 :
    finSumFinEquiv (m := 2) (n := 2) (Sum.inl 1) = (1 : Fin 4) := by decide

private theorem finSumFin2_inr0 :
    finSumFinEquiv (m := 2) (n := 2) (Sum.inr 0) = (2 : Fin 4) := by decide

private theorem finSumFin2_inr1 :
    finSumFinEquiv (m := 2) (n := 2) (Sum.inr 1) = (3 : Fin 4) := by decide

private theorem kappaLiftMatrix_g0C :
    kappaLiftMatrix g0C =
      (!![ERing.kappa, 0, 0, 0; 0, 0, ERing.kappa, 0] :
        Matrix (Fin 2) (Fin 4) ERing).submatrix id finSumFinEquiv := by
  ext r (j | j) <;> fin_cases r <;> fin_cases j <;>
    simp [g0C, finSumFin2_inl0, finSumFin2_inl1, finSumFin2_inr0, finSumFin2_inr1]

private theorem kappaLiftMatrix_g0D :
    kappaLiftMatrix g0D =
      (!![ERing.kappa, 0, 0, 0; 0, ERing.kappa, ERing.kappa, 0] :
        Matrix (Fin 2) (Fin 4) ERing).submatrix id finSumFinEquiv := by
  ext r (j | j) <;> fin_cases r <;> fin_cases j <;>
    simp [g0D, finSumFin2_inl0, finSumFin2_inl1, finSumFin2_inr0, finSumFin2_inr1]

private theorem g0C_linearIndependent : LinearIndependent (ZMod 2) g0C.row := by
  rw [Fintype.linearIndependent_iff]
  intro a ha r
  fin_cases r
  · have h := congrFun ha (.inl 0)
    simpa [Matrix.row_apply, g0C] using h
  · have h := congrFun ha (.inr 0)
    simpa [Matrix.row_apply, g0C] using h

private theorem g0D_linearIndependent : LinearIndependent (ZMod 2) g0D.row := by
  rw [Fintype.linearIndependent_iff]
  intro a ha r
  fin_cases r
  · have h := congrFun ha (.inl 0)
    simpa [Matrix.row_apply, g0D] using h
  · have h := congrFun ha (.inl 1)
    simpa [Matrix.row_apply, g0D] using h

private theorem mem_g0C_comap_iff (u : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) :
    u ∈ g0C.generatedBy.comap (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap ↔
      u.1 1 = 0 ∧ u.2 1 = 0 := by
  change (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)) u ∈ g0C.generatedBy ↔ _
  rw [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨a, ha⟩
    have h1 := congrFun ha (.inl 1)
    have h2 := congrFun ha (.inr 1)
    exact ⟨by simpa [Matrix.vecMul_eq_sum, Fin.sum_univ_two, g0C] using h1.symm,
      by simpa [Matrix.vecMul_eq_sum, Fin.sum_univ_two, g0C] using h2.symm⟩
  · rintro ⟨h1, h2⟩
    refine ⟨![u.1 0, u.2 0], ?_⟩
    ext (j | j) <;> fin_cases j <;>
      simp [Matrix.vecMul_eq_sum, Fin.sum_univ_two, g0C, h1, h2]

private theorem mem_h0C_comap_iff (u : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) :
    u ∈ h0C.generatedBy.comap (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap ↔
      u.1 0 = 0 ∧ u.2 0 = 0 := by
  change (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)) u ∈ h0C.generatedBy ↔ _
  rw [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨a, ha⟩
    have h1 := congrFun ha (.inl 0)
    have h2 := congrFun ha (.inr 0)
    exact ⟨by simpa [Matrix.vecMul_eq_sum, Fin.sum_univ_two, h0C] using h1.symm,
      by simpa [Matrix.vecMul_eq_sum, Fin.sum_univ_two, h0C] using h2.symm⟩
  · rintro ⟨h1, h2⟩
    refine ⟨![u.1 1, u.2 1], ?_⟩
    ext (j | j) <;> fin_cases j <;>
      simp [Matrix.vecMul_eq_sum, Fin.sum_univ_two, h0C, h1, h2]

private theorem mem_g0D_comap_iff (u : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) :
    u ∈ g0D.generatedBy.comap (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap ↔
      u.1 1 = u.2 0 ∧ u.2 1 = 0 := by
  change (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)) u ∈ g0D.generatedBy ↔ _
  rw [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨a, ha⟩
    have h1 : a 1 = u.1 1 := by
      simpa [Matrix.vecMul_eq_sum, Fin.sum_univ_two, g0D] using congrFun ha (.inl 1)
    have h2 : a 1 = u.2 0 := by
      simpa [Matrix.vecMul_eq_sum, Fin.sum_univ_two, g0D] using congrFun ha (.inr 0)
    have h3 : 0 = u.2 1 := by
      simpa [Matrix.vecMul_eq_sum, Fin.sum_univ_two, g0D] using congrFun ha (.inr 1)
    exact ⟨h1.symm.trans h2, h3.symm⟩
  · rintro ⟨h1, h2⟩
    refine ⟨![u.1 0, u.1 1], ?_⟩
    ext (j | j) <;> fin_cases j <;>
      simp [Matrix.vecMul_eq_sum, Fin.sum_univ_two, g0D, h1, h2]

private theorem symplecticDual_g0C_eq :
    TauCeti.symplecticDual
        (g0C.generatedBy.comap (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap) =
      h0C.generatedBy.comap (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap := by
  ext u
  rw [TauCeti.mem_symplecticDual, mem_h0C_comap_iff]
  constructor
  · intro h
    have h1 := h (![1, 0], ![0, 0]) ((mem_g0C_comap_iff _).mpr ⟨rfl, rfl⟩)
    have h2 := h (![0, 0], ![1, 0]) ((mem_g0C_comap_iff _).mpr ⟨rfl, rfl⟩)
    simp only [TauCeti.symplecticForm_apply, dotProduct, Fin.sum_univ_two] at h1 h2
    exact ⟨by simpa using h2, by simpa using h1⟩
  · rintro ⟨hu1, hu2⟩ v hv
    obtain ⟨hv1, hv2⟩ := (mem_g0C_comap_iff v).mp hv
    simp [TauCeti.symplecticForm_apply, dotProduct, Fin.sum_univ_two, hu1, hu2, hv1, hv2]

private theorem symplecticDual_g0D_mem_iff (u : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) :
    u ∈ TauCeti.symplecticDual
        (g0D.generatedBy.comap (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap) ↔
      u.2 0 = 0 ∧ u.1 0 = u.2 1 := by
  rw [TauCeti.mem_symplecticDual]
  constructor
  · intro h
    have h1 := h (![1, 0], ![0, 0]) ((mem_g0D_comap_iff _).mpr ⟨rfl, rfl⟩)
    have h2 := h (![0, 1], ![1, 0]) ((mem_g0D_comap_iff _).mpr ⟨rfl, rfl⟩)
    simp only [TauCeti.symplecticForm_apply, dotProduct, Fin.sum_univ_two] at h1 h2
    refine ⟨by simpa using h1, ?_⟩
    have h2' : u.2 1 - u.1 0 = 0 := by simpa using h2
    exact (sub_eq_zero.mp h2').symm
  · rintro ⟨hu2, hu12⟩ v hv
    obtain ⟨hv1, hv2⟩ := (mem_g0D_comap_iff v).mp hv
    simp only [TauCeti.symplecticForm_apply, dotProduct, Fin.sum_univ_two, hv2, mul_zero,
      hu2, hv1, hu12]
    ring

/-- Concrete free `E`-linear code of length `4` whose right symplectic hull is not free. -/
theorem example_rightSympHull_not_isFree :
    let G : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ERing :=
      (!![ERing.kappa, 0, 0, 0; 0, 0, ERing.kappa, 0] :
        Matrix (Fin 2) (Fin 4) ERing).submatrix id finSumFinEquiv
    let C := generatedBy G
    let G₁ : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2) :=
      (!![1, 0, 0, 0; 0, 0, 1, 0] : Matrix (Fin 2) (Fin 4) (ZMod 2)).submatrix id finSumFinEquiv
    let H₁ : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2) :=
      (!![0, 1, 0, 0; 0, 0, 0, 1] : Matrix (Fin 2) (Fin 4) (ZMod 2)).submatrix id finSumFinEquiv
    C.IsFree ∧
      C.resCode.map (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap = G₁.generatedBy ∧
      (TauCeti.symplecticDual C.resCode).map
        (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap = H₁.generatedBy ∧
      C.resCode ⊓ TauCeti.symplecticDual C.resCode = ⊥ ∧
      ¬ C.rightSympHull.IsFree := by
  intro G C G₁ H₁
  have hG : G = kappaLiftMatrix g0C := kappaLiftMatrix_g0C.symm
  have hC : C = generatedBy (kappaLiftMatrix g0C) := by dsimp [C]; rw [hG]
  have hfree : C.IsFree := by rw [hC]; exact isFree_generatedBy_kappaLiftMatrix g0C
  have hres : C.resCode =
      g0C.generatedBy.comap (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap := by
    rw [hC, generatedBy_kappaLiftMatrix_resCode]
  have hG1 : G₁ = g0C := by
    ext r (j | j) <;> fin_cases r <;> fin_cases j <;>
      simp [G₁, g0C, finSumFin2_inl0, finSumFin2_inl1, finSumFin2_inr0, finSumFin2_inr1]
  have hH1 : H₁ = h0C := by
    ext r (j | j) <;> fin_cases r <;> fin_cases j <;>
      simp [H₁, h0C, finSumFin2_inl0, finSumFin2_inl1, finSumFin2_inr0, finSumFin2_inr1]
  have hmapG : C.resCode.map (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap =
      G₁.generatedBy := by
    rw [hres, hG1]
    exact Submodule.map_comap_eq_of_surjective
      (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).surjective _
  have hdual : TauCeti.symplecticDual C.resCode =
      h0C.generatedBy.comap (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap := by
    rw [hres, symplecticDual_g0C_eq]
  have hmapH : (TauCeti.symplecticDual C.resCode).map
      (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap = H₁.generatedBy := by
    rw [hdual, hH1]
    exact Submodule.map_comap_eq_of_surjective
      (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).surjective _
  have hdisj : C.resCode ⊓ TauCeti.symplecticDual C.resCode = ⊥ := by
    ext u
    rw [Submodule.mem_inf, hdual, hres, mem_g0C_comap_iff, mem_h0C_comap_iff, Submodule.mem_bot]
    refine ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_),
      fun h ↦ by subst h; simp⟩ <;> fin_cases i <;> simp [h1, h2, h3, h4]
  have hnot : ¬ C.rightSympHull.IsFree := by
    intro hrf
    rw [ECode.isFree_def, ECode.resCode_rightSympHull, ECode.torCode_rightSympHull,
      ← (ECode.isFree_def C).mp hfree, hdisj] at hrf
    have hmem : (![1, 0], ![0, 0]) ∈ C.resCode := by
      rw [hres, mem_g0C_comap_iff]; exact ⟨rfl, rfl⟩
    rw [← hrf, Submodule.mem_bot] at hmem
    have h01 : (1 : ZMod 2) = 0 := congrFun (congrArg Prod.fst hmem) 0
    exact one_ne_zero h01
  exact ⟨hfree, hmapG, hmapH, hdisj, hnot⟩

namespace ECode

section SumDuals

variable {ι : Type*} [Fintype ι]

/-- The left symplectic dual of a sum is the intersection of the left symplectic duals. -/
@[simp] theorem leftSympDual_sup (C D : ECode ι) :
    (C ⊔ D).leftSympDual = C.leftSympDual ⊓ D.leftSympDual := by
  refine SetLike.ext fun z ↦ ?_
  rw [mem_leftSympDual, mem_inf, mem_leftSympDual, mem_leftSympDual]
  constructor
  · intro h
    exact ⟨fun w hw ↦ h w (IsConcreteLE.le_iff.mp le_sup_left hw),
      fun w hw ↦ h w (IsConcreteLE.le_iff.mp le_sup_right hw)⟩
  · rintro ⟨hC, hD⟩ w hw
    rw [mem_sup] at hw
    obtain ⟨c, hc, d, hd, rfl⟩ := hw
    rw [eSympInner_add_right, hC c hc, hD d hd, add_zero]

/-- The right symplectic dual of a sum is the intersection of the right symplectic duals. -/
@[simp] theorem rightSympDual_sup (C D : ECode ι) :
    (C ⊔ D).rightSympDual = C.rightSympDual ⊓ D.rightSympDual := by
  refine SetLike.ext fun z ↦ ?_
  rw [mem_rightSympDual, mem_inf, mem_rightSympDual, mem_rightSympDual]
  constructor
  · intro h
    exact ⟨fun w hw ↦ h w (IsConcreteLE.le_iff.mp le_sup_left hw),
      fun w hw ↦ h w (IsConcreteLE.le_iff.mp le_sup_right hw)⟩
  · rintro ⟨hC, hD⟩ w hw
    rw [mem_sup] at hw
    obtain ⟨c, hc, d, hd, rfl⟩ := hw
    rw [eSympInner_add_left, hC c hc, hD d hd, add_zero]

/-- The two-sided symplectic dual of a sum is the intersection of the two-sided symplectic
duals. -/
@[simp] theorem sympDual_sup (C D : ECode ι) :
    (C ⊔ D).sympDual = C.sympDual ⊓ D.sympDual := by
  rw [sympDual_def, sympDual_def, sympDual_def, leftSympDual_sup, rightSympDual_sup,
    inf_inf_inf_comm]

end SumDuals

end ECode

/-- Counterexample in `ECode (Fin 2)` refuting both the sum hull-rank formula and the sum LCD
closure claim: two `[4, 2]` free symplectic LCD codes whose sum has symplectic hull rank `1`
(and is not symplectic LCD). -/
theorem thm16_counterexample :
    let G_C : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ERing :=
      (!![ERing.kappa, 0, 0, 0; 0, 0, ERing.kappa, 0] :
        Matrix (Fin 2) (Fin 4) ERing).submatrix id finSumFinEquiv
    let G_D : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ERing :=
      (!![ERing.kappa, 0, 0, 0; 0, ERing.kappa, ERing.kappa, 0] :
        Matrix (Fin 2) (Fin 4) ERing).submatrix id finSumFinEquiv
    let C := generatedBy G_C
    let D := generatedBy G_D
    C.IsFree ∧ D.IsFree ∧ C.eRank = 2 ∧ D.eRank = 2 ∧
      C ≠ ⊥ ∧ D ≠ ⊥ ∧ C ≠ D ∧ C.IsSympLCD ∧ D.IsSympLCD ∧
      C.sympHull.eRank = 0 ∧ D.sympHull.eRank = 0 ∧
      C.sympHull ≤ D.sympDual ∧ D.sympHull ≤ C.sympDual ∧
      (C.sympHull ⊓ D.sympHull).eRank = 0 ∧
      (C ⊔ D).sympHull.eRank = 1 ∧ ¬ (C ⊔ D).IsSympLCD := by
  intro G_C G_D C D
  have hGC : G_C = kappaLiftMatrix g0C := kappaLiftMatrix_g0C.symm
  have hGD : G_D = kappaLiftMatrix g0D := kappaLiftMatrix_g0D.symm
  have hC : C = generatedBy (kappaLiftMatrix g0C) := by dsimp [C]; rw [hGC]
  have hD : D = generatedBy (kappaLiftMatrix g0D) := by dsimp [D]; rw [hGD]
  have hCfree : C.IsFree := by rw [hC]; exact isFree_generatedBy_kappaLiftMatrix g0C
  have hDfree : D.IsFree := by rw [hD]; exact isFree_generatedBy_kappaLiftMatrix g0D
  have hCrank : C.eRank = 2 := by
    rw [hC, eRank_generatedBy_kappaLiftMatrix, g0C_linearIndependent.rank_matrix,
      Fintype.card_fin]
  have hDrank : D.eRank = 2 := by
    rw [hD, eRank_generatedBy_kappaLiftMatrix, g0D_linearIndependent.rank_matrix,
      Fintype.card_fin]
  have hCne : C ≠ ⊥ := fun h ↦ by
    rw [h, ECode.eRank_bot] at hCrank; exact absurd hCrank (by decide)
  have hDne : D ≠ ⊥ := fun h ↦ by
    rw [h, ECode.eRank_bot] at hDrank; exact absurd hDrank (by decide)
  have hCres : C.resCode =
      g0C.generatedBy.comap (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap := by
    rw [hC, generatedBy_kappaLiftMatrix_resCode]
  have hDres : D.resCode =
      g0D.generatedBy.comap (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap := by
    rw [hD, generatedBy_kappaLiftMatrix_resCode]
  have hCDne : C ≠ D := by
    intro h
    have hmem : (![0, 1], ![1, 0]) ∈ D.resCode := by
      rw [hDres, mem_g0D_comap_iff]; exact ⟨rfl, rfl⟩
    rw [← h, hCres, mem_g0C_comap_iff] at hmem
    exact one_ne_zero hmem.1
  have hClcd : C.IsSympLCD := by
    rw [ECode.isSympLCD_iff_sympHull_eq_bot, ECode.ext_resCode_torCode,
      hCfree.resCode_sympHull_eq, hCfree.torCode_sympHull_eq, ← (ECode.isFree_def C).mp hCfree,
      ECode.resCode_bot, ECode.torCode_bot, TauCeti.symplecticHull_def, hCres,
      symplecticDual_g0C_eq]
    have hbot : g0C.generatedBy.comap (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap ⊓
        h0C.generatedBy.comap (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap = ⊥ := by
      ext u
      rw [Submodule.mem_inf, mem_g0C_comap_iff, mem_h0C_comap_iff, Submodule.mem_bot]
      refine ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_),
        fun h ↦ by subst h; simp⟩ <;> fin_cases i <;> simp [h1, h2, h3, h4]
    exact ⟨hbot, hbot⟩
  have hDlcd : D.IsSympLCD := by
    rw [ECode.isSympLCD_iff_sympHull_eq_bot, ECode.ext_resCode_torCode,
      hDfree.resCode_sympHull_eq, hDfree.torCode_sympHull_eq, ← (ECode.isFree_def D).mp hDfree,
      ECode.resCode_bot, ECode.torCode_bot, TauCeti.symplecticHull_def, hDres]
    have hbot : g0D.generatedBy.comap (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap ⊓
        TauCeti.symplecticDual
          (g0D.generatedBy.comap (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap) =
        ⊥ := by
      ext u
      rw [Submodule.mem_inf, mem_g0D_comap_iff, symplecticDual_g0D_mem_iff, Submodule.mem_bot]
      refine ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_),
        fun h ↦ by subst h; simp⟩ <;> fin_cases i <;> simp [h1, h2, h3, h4]
    exact ⟨hbot, hbot⟩
  have hChull_bot : C.sympHull = ⊥ := (ECode.isSympLCD_iff_sympHull_eq_bot C).mp hClcd
  have hDhull_bot : D.sympHull = ⊥ := (ECode.isSympLCD_iff_sympHull_eq_bot D).mp hDlcd
  have hChull_rank : C.sympHull.eRank = 0 := by rw [hChull_bot, ECode.eRank_bot]
  have hDhull_rank : D.sympHull.eRank = 0 := by rw [hDhull_bot, ECode.eRank_bot]
  have hCD_sub : C.sympHull ≤ D.sympDual := by rw [hChull_bot]; exact bot_le
  have hDC_sub : D.sympHull ≤ C.sympDual := by rw [hDhull_bot]; exact bot_le
  have hinf_rank : (C.sympHull ⊓ D.sympHull).eRank = 0 := by
    rw [hChull_bot, bot_inf_eq, ECode.eRank_bot]
  let u₀ : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) := (![0, 1], ![0, 0])
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun (congrArg Prod.fst h) 1)
  have hu₀_sum : u₀ ∈ (C ⊔ D).resCode := by
    rw [ECode.resCode_sup, Submodule.mem_sup]
    refine ⟨(![0, 0], ![1, 0]), ?_, (![0, 1], ![1, 0]), ?_, ?_⟩
    · rw [hCres, mem_g0C_comap_iff]; exact ⟨rfl, rfl⟩
    · rw [hDres, mem_g0D_comap_iff]; exact ⟨rfl, rfl⟩
    · ext i <;> fin_cases i <;> decide
  have hu₀_dual : u₀ ∈ TauCeti.symplecticDual (C ⊔ D).resCode := by
    rw [ECode.resCode_sup, CodingTheory.symplecticDual_sup, Submodule.mem_inf,
      hCres, hDres, symplecticDual_g0C_eq, mem_h0C_comap_iff, symplecticDual_g0D_mem_iff]
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  have hspan_hull : TauCeti.symplecticHull (C ⊔ D).resCode = Submodule.span (ZMod 2) {u₀} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (TauCeti.mem_symplecticHull.mpr ⟨hu₀_sum, hu₀_dual⟩)))
    intro u hu
    rw [TauCeti.mem_symplecticHull, ECode.resCode_sup, CodingTheory.symplecticDual_sup,
      Submodule.mem_inf, hCres, hDres, symplecticDual_g0C_eq, mem_h0C_comap_iff,
      symplecticDual_g0D_mem_iff] at hu
    rcases hu with ⟨_, ⟨h1, h2⟩, ⟨_, h4⟩⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨u.1 1, ?_⟩
    ext i <;> fin_cases i <;> simp [u₀, h1, h2, h4.symm.trans h1]
  have hsum_rank : (C ⊔ D).sympHull.eRank = 1 := by
    rw [(hCfree.sup hDfree).eRank_sympHull_eq_finrank_symplecticHull, hspan_hull,
      finrank_span_singleton hu₀_ne]
  have hsum_not_lcd : ¬ (C ⊔ D).IsSympLCD := by
    intro hlcd
    rw [ECode.isSympLCD_iff_sympHull_eq_bot] at hlcd
    rw [hlcd, ECode.eRank_bot] at hsum_rank
    exact absurd hsum_rank (by decide)
  exact ⟨hCfree, hDfree, hCrank, hDrank, hCne, hDne, hCDne, hClcd, hDlcd,
    hChull_rank, hDhull_rank, hCD_sub, hDC_sub, hinf_rank, hsum_rank, hsum_not_lcd⟩

/-- Refutation of the conjectured formula `rank(SHull(C + D)) = l₁ + l₂ - l` for sums of free
`E`-linear codes. -/
theorem not_thm16_sum_sympHull_rank :
    ¬ (∀ (n k k' l₁ l₂ l : ℕ) (C D : ECode (Fin n)),
      C.IsFree → D.IsFree → C.eRank = k → D.eRank = k' →
        C.sympHull.eRank = l₁ → D.sympHull.eRank = l₂ →
        C.sympHull ≤ D.sympDual → D.sympHull ≤ C.sympDual →
        (C.sympHull ⊓ D.sympHull).eRank = l →
        (C ⊔ D).sympHull.eRank = l₁ + l₂ - l) := by
  intro hall
  obtain ⟨hCfree, hDfree, hCrank, hDrank, _, _, _, _, _, hChull, hDhull,
    hCD, hDC, hinf, hsum, _⟩ := thm16_counterexample
  have heq := hall 2 2 2 0 0 0 _ _ hCfree hDfree hCrank hDrank hChull hDhull hCD hDC hinf
  omega

/-- Refutation of the conjectured closure of symplectic LCD `E`-linear codes under sum. -/
theorem not_cor_sum_isSympLCD :
    ¬ (∀ (n : ℕ) (C D : ECode (Fin n)), C.IsSympLCD → D.IsSympLCD → (C ⊔ D).IsSympLCD) := by
  intro hall
  obtain ⟨_, _, _, _, _, _, _, hClcd, hDlcd, _, _, _, _, _, _, hsum_not_lcd⟩ :=
    thm16_counterexample
  exact hsum_not_lcd (hall 2 _ _ hClcd hDlcd)

/-- Strengthened refutation of symplectic LCD sum closure with `0 < n`, freeness, non-triviality,
and distinctness hypotheses. -/
theorem not_cor_sum_isSympLCD_of_isFree_ne_bot :
    ¬ (∀ (n : ℕ) (C D : ECode (Fin n)),
      0 < n → C.IsFree → D.IsFree → C ≠ ⊥ → D ≠ ⊥ → C ≠ D →
        C.IsSympLCD → D.IsSympLCD → (C ⊔ D).IsSympLCD) := by
  intro hall
  obtain ⟨hCfree, hDfree, _, _, hCne, hDne, hCDne, hClcd, hDlcd,
    _, _, _, _, _, _, hsum_not_lcd⟩ := thm16_counterexample
  exact hsum_not_lcd (hall 2 _ _ (by decide) hCfree hDfree hCne hDne hCDne hClcd hDlcd)

/-- Non-vacuity witness showing the hypotheses of the sum hull-rank theorem are jointly
satisfiable by distinct nonzero free codes. -/
theorem thm16_hypotheses_nonvacuous :
    ∃ (n k k' l₁ l₂ l : ℕ) (C D : ECode (Fin n)),
      0 < n ∧ C ≠ ⊥ ∧ D ≠ ⊥ ∧ C ≠ D ∧ C.IsFree ∧ D.IsFree ∧
        C.eRank = k ∧ D.eRank = k' ∧ C.sympHull.eRank = l₁ ∧ D.sympHull.eRank = l₂ ∧
        C.sympHull ≤ D.sympDual ∧ D.sympHull ≤ C.sympDual ∧
        (C.sympHull ⊓ D.sympHull).eRank = l := by
  obtain ⟨hCfree, hDfree, hCrank, hDrank, hCne, hDne, hCDne, _, _, hChull, hDhull,
    hCD, hDC, hinf, _, _⟩ := thm16_counterexample
  exact ⟨2, 2, 2, 0, 0, 0, _, _, by decide, hCne, hDne, hCDne, hCfree, hDfree,
    hCrank, hDrank, hChull, hDhull, hCD, hDC, hinf⟩

/-- Non-vacuity witness showing the hypotheses of the sum symplectic-LCD corollary are jointly
satisfiable by distinct nonzero free codes. -/
theorem cor_sum_isSympLCD_hypotheses_nonvacuous :
    ∃ (n : ℕ) (C D : ECode (Fin n)),
      0 < n ∧ C.IsFree ∧ D.IsFree ∧ C ≠ ⊥ ∧ D ≠ ⊥ ∧ C ≠ D ∧ C.IsSympLCD ∧ D.IsSympLCD := by
  obtain ⟨hCfree, hDfree, _, _, hCne, hDne, hCDne, hClcd, hDlcd,
    _, _, _, _, _, _, _⟩ := thm16_counterexample
  exact ⟨2, _, _, by decide, hCfree, hDfree, hCne, hDne, hCDne, hClcd, hDlcd⟩

end Papers.arxiv_2601_06609
