module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shanlin Guan, Yuqin Guo, "Constant Chern
   holomorphic sectional curvature on two-step solvmanifolds", arXiv:2610.34820,
   https://arxiv.org/abs/2610.34820. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34820.AdmissibleFrame

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Trace

/-!
# Pure Type III Two-Step Solvable Hermitian Lie Algebras

Formalizes Section 4 (`Pure type III`) of `arXiv:2610.34820`:

1. **Ideal and quotient structure (`prop_pureIII_algebra`)**: In pure type III (`W = 0`),
   `𝔥 = fsH J` is a `J`-invariant abelian ideal (`fsHIdeal`), inducing an abelian complex
   structure `pureIII_quotJ` on `L ⧸ fsHIdeal` with `L ⧸ fsHIdeal = V_quot ⊕ J̄ V_quot` and
   `(L ⧸ fsHIdeal)' = V_quot`, while the commutative associative algebra `(V, ∘)` satisfies
   `V ∘ V = V` (`pureIII_vPow_two_eq_top`), and `V ≠ 0` when `L` is nonabelian
   (`fsV_ne_bot_of_isPureTypeIII`).
2. **Vanishing lemma (`lem_pureIII_zero`)**: Under unimodularity and nonabelianness, `𝔥 ≠ 0`,
   `𝒟_i = 0`, and `R_{i\bar y} = R_{x\bar i} = 0` for all `𝔥^{1,0}`-indices `i` and all
   `x, y ∈ 𝔤^{1,0}`.
3. **Nonexistence theorem (`thm_pureIII`)**: No nonabelian unimodular two-step solvable
   Hermitian Lie algebra of pure type III admits constant Chern holomorphic sectional curvature.

## Main declarations

- `Papers.arxiv_2610_34820.fsH_ideal`, `fsHIdeal`, `pureIII_quotJ`, `pureIII_quotV`,
  `pureIII_quotJ_isAbelian`, `pureIII_quot_isCompl`, `pureIII_quot_derivedSeries_one`,
  `pureIII_vPow_two_eq_top`, `fsV_ne_bot_of_isPureTypeIII`, `prop_pureIII_algebra`.
- `Papers.arxiv_2610_34820.fsH_ne_bot_of_isPureTypeIII`, `lem_pureIII_zero`.
- `Papers.arxiv_2610_34820.thm_pureIII`.

## Source correspondence

- Section 4 of `arXiv:2610.34820`:
  - Proposition 4.1 (`prop:pureIII-algebra`): `fsH_ideal`, `fsHIdeal`, `pureIII_quotJ`,
    `pureIII_vPow_two_eq_top`, `prop_pureIII_algebra`.
  - Lemma 4.2 (`lem:pureIII-zero`): `fsH_ne_bot_of_isPureTypeIII`, `lem_pureIII_zero`.
  - Theorem 4.3 (`thm:pureIII`) and Eqs. (23)–(30): `thm_pureIII`.
-/

public section

open scoped TensorProduct ComplexOrder Matrix

namespace Papers.arxiv_2610_34820

section PureIIIAlgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
variable {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}

private lemma pureIII_fsDeriv_sup_map_J_eq_top (h : IsHermitianLieAlgebra J g)
    (hIII : IsPureTypeIII L J g) :
    fsDeriv L ⊔ (fsDeriv L).map J = ⊤ := by
  have htop := fsH_sup_fsV_sup_J_sup_fsW_eq_top h
  rw [(isPureTypeIII_def J g).mp hIII, sup_bot_eq, ← fsDeriv_sup_map_J_eq h] at htop
  exact htop

/-- In pure type III (`W = 0`) on a two-step solvable Hermitian Lie algebra, `𝔥 = fsH J` is an
ideal of `L`. -/
theorem fsH_ideal (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hIII : IsPureTypeIII L J g) :
    ∀ x : L, ∀ u ∈ fsH J, ⁅x, u⁆ ∈ fsH J := by
  intro x u hu
  have hxmem : x ∈ fsDeriv L ⊔ (fsDeriv L).map J := by
    rw [pureIII_fsDeriv_sup_map_J_eq_top h hIII]
    exact Submodule.mem_top
  rcases Submodule.mem_sup.mp hxmem with ⟨v₁, hv₁, b, ⟨v₂, hv₂, rfl⟩, rfl⟩
  rw [add_lie, fsDeriv_bracket_eq_zero htwo hv₁ (fsH_le_fsDeriv hu), zero_add]
  have huD : u ∈ fsDeriv L := fsH_le_fsDeriv hu
  have hJuD : J u ∈ fsDeriv L := ((mem_fsH_iff_J h.isComplex).mp hu).2
  have hN : ⁅J v₂, J u⁆ - J ⁅J v₂, u⁆ - J ⁅v₂, J u⁆ - ⁅v₂, u⁆ = 0 := by
    have h1 := LinearMap.congr_fun (LinearMap.congr_fun h.isComplex.2 v₂) u
    rwa [LinearMap.nijenhuisTorsion_of_comp_self_eq_neg_id _ h.isComplex.1,
      LieAlgebra.lieBracket_apply, LieAlgebra.lieBracket_apply, LieAlgebra.lieBracket_apply,
      LieAlgebra.lieBracket_apply, LinearMap.zero_apply] at h1
  rw [fsDeriv_bracket_eq_zero htwo hv₂ hJuD, fsDeriv_bracket_eq_zero htwo hv₂ huD,
    map_zero, sub_zero, sub_zero, sub_eq_zero] at hN
  rw [mem_fsH_iff_J h.isComplex]
  exact ⟨lie_mem_fsDeriv _ _, by rw [← hN]; exact lie_mem_fsDeriv _ _⟩

/-- The `J`-invariant abelian ideal `𝔥 = fsH J` of a pure type III two-step solvable Hermitian
Lie algebra. -/
def fsHIdeal (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hIII : IsPureTypeIII L J g) : LieIdeal ℝ L where
  toSubmodule := fsH J
  lie_mem := fun {x y} hy ↦ fsH_ideal h htwo hIII x y hy

theorem fsHIdeal_toSubmodule (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hIII : IsPureTypeIII L J g) :
    (fsHIdeal h htwo hIII : Submodule ℝ L) = fsH J := by
  rw [fsHIdeal]; rfl

@[simp] theorem mem_fsHIdeal (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hIII : IsPureTypeIII L J g) {x : L} :
    x ∈ fsHIdeal h htwo hIII ↔ x ∈ fsH J := Iff.rfl

theorem fsHIdeal_J_mem (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hIII : IsPureTypeIII L J g) {x : L} (hx : x ∈ fsHIdeal h htwo hIII) :
    J x ∈ fsHIdeal h htwo hIII := by
  rw [mem_fsHIdeal] at hx ⊢
  exact fsH_J_mem h.isComplex x hx

theorem fsHIdeal_abelian (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hIII : IsPureTypeIII L J g) :
    IsLieAbelian (fsHIdeal h htwo hIII) :=
  ⟨fun a b ↦ Subtype.ext (fsH_bracket_eq_zero htwo
    ((mem_fsHIdeal h htwo hIII).mp a.2) ((mem_fsHIdeal h htwo hIII).mp b.2))⟩

/-- The complex structure `J̄` induced by `J` on the quotient Lie algebra `L ⧸ fsHIdeal`. -/
def pureIII_quotJ (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hIII : IsPureTypeIII L J g) :
    Module.End ℝ (L ⧸ fsHIdeal h htwo hIII) :=
  Submodule.mapQ (fsHIdeal h htwo hIII).toSubmodule (fsHIdeal h htwo hIII).toSubmodule J
    fun _ hx ↦ fsHIdeal_J_mem h htwo hIII hx

@[simp] theorem pureIII_quotJ_mk (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hIII : IsPureTypeIII L J g) (x : L) :
    pureIII_quotJ h htwo hIII (LieSubmodule.Quotient.mk x) =
      LieSubmodule.Quotient.mk (J x) := by
  rw [pureIII_quotJ, Submodule.mapQ_apply]

theorem pureIII_quotJ_mkQ (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hIII : IsPureTypeIII L J g) (x : L) :
    pureIII_quotJ h htwo hIII ((fsHIdeal h htwo hIII).mkQ x) =
      (fsHIdeal h htwo hIII).mkQ (J x) := by
  rw [LieIdeal.mkQ_apply]; exact pureIII_quotJ_mk h htwo hIII x

/-- The image of `fsV J g` inside the quotient `L ⧸ fsHIdeal`. -/
def pureIII_quotV (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hIII : IsPureTypeIII L J g) :
    Submodule ℝ (L ⧸ fsHIdeal h htwo hIII) :=
  (fsV J g).map (fsHIdeal h htwo hIII).mkQ.toLinearMap

theorem pureIII_quotV_def (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hIII : IsPureTypeIII L J g) :
    pureIII_quotV h htwo hIII = (fsV J g).map (fsHIdeal h htwo hIII).mkQ.toLinearMap := by
  rw [pureIII_quotV]

@[simp] theorem mem_pureIII_quotV (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hIII : IsPureTypeIII L J g) {z : L ⧸ fsHIdeal h htwo hIII} :
    z ∈ pureIII_quotV h htwo hIII ↔ ∃ v ∈ fsV J g, LieSubmodule.Quotient.mk v = z := by
  rw [pureIII_quotV_def, Submodule.mem_map]
  refine ⟨fun ⟨v, hv, heq⟩ ↦ ⟨v, hv, ?_⟩, fun ⟨v, hv, heq⟩ ↦ ⟨v, hv, ?_⟩⟩
  · simpa only [LieHom.coe_toLinearMap, LieIdeal.mkQ_apply] using heq
  · simpa only [LieHom.coe_toLinearMap, LieIdeal.mkQ_apply] using heq

omit [FiniteDimensional ℝ L] in
private lemma quot_mk_surjective (I : LieIdeal ℝ L) :
    Function.Surjective (LieSubmodule.Quotient.mk : L → L ⧸ I) :=
  LieSubmodule.Quotient.surjective_mk' I

omit [FiniteDimensional ℝ L] in
private lemma mkQ_eq_mk (I : LieIdeal ℝ L) (x : L) :
    I.mkQ x = LieSubmodule.Quotient.mk x := rfl

/-- In `L ⧸ fsHIdeal`, we have `L ⧸ fsHIdeal = V_quot ⊕ J̄ V_quot`. -/
theorem pureIII_quot_isCompl (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hIII : IsPureTypeIII L J g) :
    IsCompl (pureIII_quotV h htwo hIII)
      ((pureIII_quotV h htwo hIII).map (pureIII_quotJ h htwo hIII)) := by
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro _ hz₁ ⟨w, hw₂, rfl⟩
    change pureIII_quotJ h htwo hIII w ∈ pureIII_quotV h htwo hIII at hz₁
    change w ∈ pureIII_quotV h htwo hIII at hw₂
    rw [mem_pureIII_quotV] at hz₁ hw₂
    rcases hz₁ with ⟨v₁, hv₁, hv₁_eq⟩
    rcases hw₂ with ⟨v₂, hv₂, rfl⟩
    rw [pureIII_quotJ_mk] at hv₁_eq
    have hsub0 : (LieSubmodule.Quotient.mk (v₁ - J v₂) : L ⧸ fsHIdeal h htwo hIII) = 0 := by
      rw [← mkQ_eq_mk, map_sub, mkQ_eq_mk, mkQ_eq_mk, hv₁_eq, sub_self]
    rw [LieSubmodule.Quotient.mk_eq_zero', mem_fsHIdeal] at hsub0
    have hmem : v₁ - J v₂ ∈ fsV J g ⊔ (fsV J g).map J :=
      Submodule.sub_mem _ (Submodule.mem_sup_left hv₁)
        (Submodule.mem_sup_right ⟨v₂, hv₂, rfl⟩)
    have hv0 : v₁ - J v₂ = 0 :=
      Submodule.disjoint_def.mp (disjoint_fsH_fsV_sup_map_J h) _ hsub0 hmem
    have hv12 : v₁ = J v₂ := sub_eq_zero.mp hv0
    have hv1_zero : v₁ = 0 := by
      refine Submodule.disjoint_def.mp (disjoint_fsV_map_J h) v₁ hv₁ ?_
      rw [hv12]; exact ⟨v₂, hv₂, rfl⟩
    rw [pureIII_quotJ_mk, ← hv₁_eq, hv1_zero, ← mkQ_eq_mk, map_zero]
  · rw [codisjoint_iff_le_sup, top_le_iff, eq_top_iff]
    intro z _
    obtain ⟨x, rfl⟩ := quot_mk_surjective (fsHIdeal h htwo hIII) z
    have htop := fsH_sup_fsV_sup_J_sup_fsW_eq_top h
    rw [(isPureTypeIII_def J g).mp hIII, sup_bot_eq] at htop
    have hx : x ∈ fsH J ⊔ (fsV J g ⊔ (fsV J g).map J) := by rw [htop]; exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, y, hy, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨v₁, hv₁, b, ⟨v₂, hv₂, rfl⟩, rfl⟩
    have hu0 : (LieSubmodule.Quotient.mk u : L ⧸ fsHIdeal h htwo hIII) = 0 := by
      rw [LieSubmodule.Quotient.mk_eq_zero', mem_fsHIdeal]; exact hu
    rw [← mkQ_eq_mk, map_add, map_add, mkQ_eq_mk, hu0, zero_add, mkQ_eq_mk, mkQ_eq_mk]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · exact (mem_pureIII_quotV h htwo hIII).mpr ⟨v₁, hv₁, rfl⟩
    · refine ⟨LieSubmodule.Quotient.mk v₂, (mem_pureIII_quotV h htwo hIII).mpr ⟨v₂, hv₂, rfl⟩, ?_⟩
      exact pureIII_quotJ_mk h htwo hIII v₂

/-- The derived ideal of `L ⧸ fsHIdeal` equals `pureIII_quotV`. -/
theorem pureIII_quot_derivedSeries_one (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hIII : IsPureTypeIII L J g) :
    (LieAlgebra.derivedSeries ℝ (L ⧸ fsHIdeal h htwo hIII) 1).toSubmodule =
      pureIII_quotV h htwo hIII := by
  apply le_antisymm
  · rw [show (LieAlgebra.derivedSeries ℝ (L ⧸ fsHIdeal h htwo hIII) 1).toSubmodule =
        Submodule.span ℝ {x : L ⧸ fsHIdeal h htwo hIII | ∃ a b, ⁅a, b⁆ = x} from
        LieAlgebra.coe_derivedSeries_one_eq ℝ _, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    obtain ⟨x, rfl⟩ := quot_mk_surjective (fsHIdeal h htwo hIII) a
    obtain ⟨y, rfl⟩ := quot_mk_surjective (fsHIdeal h htwo hIII) b
    rw [← LieSubmodule.Quotient.mk_bracket]
    have hxy : ⁅x, y⁆ ∈ fsH J ⊔ fsV J g := by
      rw [← fsDeriv_eq_fsH_sup_fsV h]; exact lie_mem_fsDeriv x y
    rcases Submodule.mem_sup.mp hxy with ⟨u, hu, v, hv, huv⟩
    have hu0 : (LieSubmodule.Quotient.mk u : L ⧸ fsHIdeal h htwo hIII) = 0 := by
      rw [LieSubmodule.Quotient.mk_eq_zero', mem_fsHIdeal]; exact hu
    rw [← huv, ← mkQ_eq_mk, map_add, mkQ_eq_mk, hu0, zero_add, mkQ_eq_mk]
    exact (mem_pureIII_quotV h htwo hIII).mpr ⟨v, hv, rfl⟩
  · rw [pureIII_quotV_def, Submodule.map_le_iff_le_comap]
    intro v hv
    have hvD : v ∈ (LieAlgebra.derivedSeries ℝ L 1 : Submodule ℝ L) := fsV_le_fsDeriv hv
    clear hv
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hvD
    change (fsHIdeal h htwo hIII).mkQ v ∈
      (LieAlgebra.derivedSeries ℝ (L ⧸ fsHIdeal h htwo hIII) 1 : Submodule ℝ _)
    induction hvD using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨a, b, rfl⟩
      rw [LieHom.map_lie]
      change _ ∈ fsDeriv (L ⧸ fsHIdeal h htwo hIII)
      exact lie_mem_fsDeriv _ _
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- The induced complex structure `pureIII_quotJ` on `L ⧸ fsHIdeal` is abelian. -/
theorem pureIII_quotJ_isAbelian (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hIII : IsPureTypeIII L J g) :
    LinearMap.IsAbelianComplexLieStructure
      (LieAlgebra.lieBracket ℝ (L ⧸ fsHIdeal h htwo hIII)) (pureIII_quotJ h htwo hIII) := by
  refine LinearMap.isComplexLieStructure_of_abelian ?_ ?_
  · ext z
    obtain ⟨x, rfl⟩ := quot_mk_surjective (fsHIdeal h htwo hIII) z
    rw [← mkQ_eq_mk]
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply, pureIII_quotJ_mkQ,
      h.J_apply_J, map_neg]
  · intro a b
    obtain ⟨x, rfl⟩ := quot_mk_surjective (fsHIdeal h htwo hIII) a
    obtain ⟨y, rfl⟩ := quot_mk_surjective (fsHIdeal h htwo hIII) b
    rw [← mkQ_eq_mk, ← mkQ_eq_mk]
    have hN : ⁅J x, J y⁆ - J ⁅J x, y⁆ - J ⁅x, J y⁆ - ⁅x, y⁆ = 0 := by
      have h1 := LinearMap.congr_fun (LinearMap.congr_fun h.isComplex.2 x) y
      rwa [LinearMap.nijenhuisTorsion_of_comp_self_eq_neg_id _ h.isComplex.1,
        LieAlgebra.lieBracket_apply, LieAlgebra.lieBracket_apply, LieAlgebra.lieBracket_apply,
        LieAlgebra.lieBracket_apply, LinearMap.zero_apply] at h1
    have hN' : ⁅J x, J y⁆ - ⁅x, y⁆ = J (⁅J x, y⁆ + ⁅x, J y⁆) := by
      rw [map_add]; exact eq_of_sub_eq_zero (by rw [← hN]; abel)
    have hqN : ⁅pureIII_quotJ h htwo hIII ((fsHIdeal h htwo hIII).mkQ x),
          pureIII_quotJ h htwo hIII ((fsHIdeal h htwo hIII).mkQ y)⁆ -
        (fsHIdeal h htwo hIII).mkQ ⁅x, y⁆ =
        pureIII_quotJ h htwo hIII ((fsHIdeal h htwo hIII).mkQ (⁅J x, y⁆ + ⁅x, J y⁆)) := by
      simp only [pureIII_quotJ_mkQ, ← LieHom.map_lie, ← map_sub, hN']
    have hleft : ⁅pureIII_quotJ h htwo hIII ((fsHIdeal h htwo hIII).mkQ x),
          pureIII_quotJ h htwo hIII ((fsHIdeal h htwo hIII).mkQ y)⁆ -
        (LieAlgebra.lieBracket ℝ (L ⧸ fsHIdeal h htwo hIII))
          ((fsHIdeal h htwo hIII).mkQ x) ((fsHIdeal h htwo hIII).mkQ y) ∈
        pureIII_quotV h htwo hIII := by
      rw [← pureIII_quot_derivedSeries_one h htwo hIII]
      change _ ∈ fsDeriv (L ⧸ fsHIdeal h htwo hIII)
      exact (fsDeriv _).sub_mem (lie_mem_fsDeriv _ _)
        (by rw [LieAlgebra.lieBracket_apply]; exact lie_mem_fsDeriv _ _)
    have hright : pureIII_quotJ h htwo hIII ((fsHIdeal h htwo hIII).mkQ (⁅J x, y⁆ + ⁅x, J y⁆)) ∈
        (pureIII_quotV h htwo hIII).map (pureIII_quotJ h htwo hIII) := by
      refine ⟨(fsHIdeal h htwo hIII).mkQ (⁅J x, y⁆ + ⁅x, J y⁆), ?_, rfl⟩
      rw [← pureIII_quot_derivedSeries_one h htwo hIII, map_add, LieHom.map_lie, LieHom.map_lie]
      change _ ∈ fsDeriv (L ⧸ fsHIdeal h htwo hIII)
      exact (fsDeriv _).add_mem (lie_mem_fsDeriv _ _) (lie_mem_fsDeriv _ _)
    have hzero : ⁅pureIII_quotJ h htwo hIII ((fsHIdeal h htwo hIII).mkQ x),
          pureIII_quotJ h htwo hIII ((fsHIdeal h htwo hIII).mkQ y)⁆ -
        (LieAlgebra.lieBracket ℝ (L ⧸ fsHIdeal h htwo hIII))
          ((fsHIdeal h htwo hIII).mkQ x) ((fsHIdeal h htwo hIII).mkQ y) = 0 := by
      refine Submodule.disjoint_def.mp (pureIII_quot_isCompl h htwo hIII).disjoint _ hleft ?_
      rw [LieAlgebra.lieBracket_apply, ← LieHom.map_lie, hqN]
      exact hright
    exact sub_eq_zero.mp hzero

/-- In pure type III, the commutative associative algebra `(V, ∘)` satisfies `V ∘ V = V`. -/
theorem pureIII_vPow_two_eq_top {h : IsHermitianLieAlgebra J g} (F : AdmissibleFrame h)
    (htwo : IsTwoStepSolvable L) (hIII : IsPureTypeIII L J g) :
    vPow F 2 = ⊤ := by
  let S : Submodule ℝ L := fsH J ⊔ (vPow F 2).map (fsV J g).subtype
  have hbr_mem : ∀ a b : L, ⁅a, b⁆ ∈ S := by
    have hdecomp : ∀ x : L, x ∈ fsH J ⊔ (fsV J g ⊔ (fsV J g).map J) := by
      intro x
      have htop := fsH_sup_fsV_sup_J_sup_fsW_eq_top h
      rw [(isPureTypeIII_def J g).mp hIII, sup_bot_eq] at htop
      rw [htop]; exact Submodule.mem_top
    have hJJ_mem : ∀ w₁ w₂ : L, w₁ ∈ fsV J g → w₂ ∈ fsV J g → ⁅J w₁, J w₂⁆ ∈ fsH J := by
      intro w₁ w₂ hw₁ hw₂
      have hN : ⁅J w₁, J w₂⁆ - J ⁅J w₁, w₂⁆ - J ⁅w₁, J w₂⁆ - ⁅w₁, w₂⁆ = 0 := by
        have h1 := LinearMap.congr_fun (LinearMap.congr_fun h.isComplex.2 w₁) w₂
        rwa [LinearMap.nijenhuisTorsion_of_comp_self_eq_neg_id _ h.isComplex.1,
          LieAlgebra.lieBracket_apply, LieAlgebra.lieBracket_apply, LieAlgebra.lieBracket_apply,
          LieAlgebra.lieBracket_apply, LinearMap.zero_apply] at h1
      rw [fsDeriv_bracket_eq_zero htwo (fsV_le_fsDeriv hw₁) (fsV_le_fsDeriv hw₂), sub_zero] at hN
      have hJeq : ⁅J w₁, J w₂⁆ = J (⁅J w₁, w₂⁆ + ⁅w₁, J w₂⁆) := by
        rw [map_add]; exact eq_of_sub_eq_zero (by rw [← hN]; abel)
      have hin : ⁅J w₁, w₂⁆ + ⁅w₁, J w₂⁆ ∈ fsH J := by
        rw [mem_fsH_iff_J h.isComplex]
        exact ⟨(fsDeriv L).add_mem (lie_mem_fsDeriv _ _) (lie_mem_fsDeriv _ _),
          by rw [← hJeq]; exact lie_mem_fsDeriv _ _⟩
      rw [hJeq]; exact fsH_J_mem h.isComplex _ hin
    have hJv_mem : ∀ (w v : fsV J g), ⁅J w.1, v.1⁆ ∈ S := by
      intro w v
      have hm := vBracket_sub_two_smul_vMul_mem_fsH F htwo w v
      have hv2 : (2 : ℝ) • vMul F w v ∈ vPow F 2 := by
        rw [vPow_two]
        exact Submodule.smul_mem _ 2 (Submodule.subset_span ⟨w, v, rfl⟩)
      have heq : ⁅J w.1, v.1⁆ =
          (⁅J w.1, v.1⁆ - (2 : ℝ) • (vMul F w v).1) + ((2 : ℝ) • vMul F w v).1 := by
        simp only [SetLike.val_smul]; abel
      rw [heq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hm)
        (Submodule.mem_sup_right ⟨_, hv2, rfl⟩)
    intro a b
    rcases Submodule.mem_sup.mp (hdecomp a) with ⟨h₁, hh₁, y₁, hy₁, rfl⟩
    rcases Submodule.mem_sup.mp hy₁ with ⟨v₁, hv₁, b₁, ⟨w₁, hw₁, rfl⟩, rfl⟩
    rcases Submodule.mem_sup.mp (hdecomp b) with ⟨h₂, hh₂, y₂, hy₂, rfl⟩
    rcases Submodule.mem_sup.mp hy₂ with ⟨v₂, hv₂, b₂, ⟨w₂, hw₂, rfl⟩, rfl⟩
    simp only [add_lie, lie_add]
    have hl : ∀ z : L, ⁅h₁, z⁆ ∈ S := fun z ↦ by
      rw [← lie_skew h₁ z]
      exact S.neg_mem (Submodule.mem_sup_left (fsH_ideal h htwo hIII z h₁ hh₁))
    have hr : ∀ z : L, ⁅z, h₂⁆ ∈ S := fun z ↦
      Submodule.mem_sup_left (fsH_ideal h htwo hIII z h₂ hh₂)
    have hvv : ⁅v₁, v₂⁆ ∈ S := by
      rw [fsDeriv_bracket_eq_zero htwo (fsV_le_fsDeriv hv₁) (fsV_le_fsDeriv hv₂)]
      exact S.zero_mem
    have hvw : ⁅v₁, J w₂⁆ ∈ S := by
      rw [← lie_skew v₁ (J w₂)]
      exact S.neg_mem (hJv_mem ⟨w₂, hw₂⟩ ⟨v₁, hv₁⟩)
    have hwv : ⁅J w₁, v₂⁆ ∈ S := hJv_mem ⟨w₁, hw₁⟩ ⟨v₂, hv₂⟩
    have hww : ⁅J w₁, J w₂⁆ ∈ S := Submodule.mem_sup_left (hJJ_mem w₁ w₂ hw₁ hw₂)
    repeat first
      | apply S.add_mem
      | exact hl _
      | exact hr _
      | exact hvv
      | exact hvw
      | exact hwv
      | exact hww
  have hDle : fsDeriv L ≤ S := by
    change (LieAlgebra.derivedSeries ℝ L 1 : Submodule ℝ L) ≤ S
    rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    exact hbr_mem a b
  rw [eq_top_iff]
  intro z _
  have hzS : z.1 ∈ S := hDle (fsV_le_fsDeriv z.2)
  rcases Submodule.mem_sup.mp hzS with ⟨u, hu, _, ⟨w, hw, rfl⟩, hzuw⟩
  have huV : u ∈ fsV J g := by
    have heq : u = (z - w).1 := by
      change u = z.1 - w.1; rw [← hzuw]; simp
    rw [heq]; exact (z - w).2
  have hu0 : u = 0 := Submodule.disjoint_def.mp (disjoint_fsH_fsV h) u hu huV
  rw [hu0, zero_add] at hzuw
  have hzw : w = z := Subtype.ext hzuw
  rwa [← hzw]

/-- A nonabelian two-step solvable Hermitian Lie algebra of pure type III has `V ≠ 0`. -/
theorem fsV_ne_bot_of_isPureTypeIII (h : IsHermitianLieAlgebra J g)
    (htwo : IsTwoStepSolvable L) (hIII : IsPureTypeIII L J g)
    (hnonab : ¬ IsLieAbelian L) :
    fsV J g ≠ ⊥ := by
  intro hV
  have hJ_eq : (fsDeriv L).map J = fsDeriv L := (fsV_eq_bot_iff_map_J_eq h).mp hV
  have hD_top : fsDeriv L = ⊤ := by
    have htop := pureIII_fsDeriv_sup_map_J_eq_top h hIII
    rwa [hJ_eq, sup_idem] at htop
  apply hnonab
  refine ⟨fun x y ↦ ?_⟩
  exact fsDeriv_bracket_eq_zero htwo (hD_top ▸ Submodule.mem_top) (hD_top ▸ Submodule.mem_top)

/-- Proposition 4.1 (`prop:pureIII-algebra`): in pure type III, `𝔥` is a `J`-invariant abelian
ideal, `L ⧸ 𝔥` inherits an abelian complex structure with `L ⧸ 𝔥 = V_quot ⊕ J̄ V_quot` and
`(L ⧸ 𝔥)' = V_quot`, and `(V, ∘)` is a commutative associative algebra with `V ∘ V = V`. -/
theorem prop_pureIII_algebra (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hIII : IsPureTypeIII L J g) :
    (∀ x ∈ fsHIdeal h htwo hIII, J x ∈ fsHIdeal h htwo hIII) ∧
      IsLieAbelian (fsHIdeal h htwo hIII) ∧
      LinearMap.IsAbelianComplexLieStructure
        (LieAlgebra.lieBracket ℝ (L ⧸ fsHIdeal h htwo hIII)) (pureIII_quotJ h htwo hIII) ∧
      IsCompl (pureIII_quotV h htwo hIII)
        ((pureIII_quotV h htwo hIII).map (pureIII_quotJ h htwo hIII)) ∧
      (LieAlgebra.derivedSeries ℝ (L ⧸ fsHIdeal h htwo hIII) 1).toSubmodule =
        pureIII_quotV h htwo hIII ∧
      ∀ F : AdmissibleFrame h, vPow F 2 = ⊤ :=
  ⟨fun _ hx ↦ fsHIdeal_J_mem h htwo hIII hx,
   fsHIdeal_abelian h htwo hIII,
   pureIII_quotJ_isAbelian h htwo hIII,
   pureIII_quot_isCompl h htwo hIII,
   pureIII_quot_derivedSeries_one h htwo hIII,
   fun F ↦ pureIII_vPow_two_eq_top F htwo hIII⟩

end PureIIIAlgebra

section PureIIILemma

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
variable {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}

omit [FiniteDimensional ℝ L] in
private lemma pureIII_m_eq_zero {h : IsHermitianLieAlgebra J g} (F : AdmissibleFrame h)
    (hIII : IsPureTypeIII L J g) [FiniteDimensional ℝ L] : F.m = 0 :=
  F.m_eq_zero_iff.mpr ((isPureTypeIII_def J g).mp hIII)

private lemma pureIII_isEmpty_fin_m {h : IsHermitianLieAlgebra J g} (F : AdmissibleFrame h)
    (hIII : IsPureTypeIII L J g) : IsEmpty (Fin F.m) := by
  have hm : F.m = 0 := pureIII_m_eq_zero F hIII
  exact ⟨fun a ↦ Nat.not_lt_zero a.1 (hm ▸ a.isLt)⟩

private lemma pureIII_bracket_complexSub_fsH_left (h : IsHermitianLieAlgebra J g)
    (htwo : IsTwoStepSolvable L) (hIII : IsPureTypeIII L J g) {u : ℂ ⊗[ℝ] L}
    (hu : u ∈ complexSub (fsH J)) (v : ℂ ⊗[ℝ] L) :
    ⁅u, v⁆ ∈ complexSub (fsH J) := by
  rw [mem_complexSub_iff] at hu ⊢
  obtain ⟨x₁, y₁, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul u
  obtain ⟨x₂, y₂, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul v
  simp only [map_add, TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, one_smul, zero_smul, add_zero, zero_add] at hu
  have hbr : ⁅(1 : ℂ) ⊗ₜ[ℝ] x₁ + Complex.I ⊗ₜ[ℝ] y₁,
        (1 : ℂ) ⊗ₜ[ℝ] x₂ + Complex.I ⊗ₜ[ℝ] y₂⁆ =
      (1 : ℂ) ⊗ₜ[ℝ] (⁅x₁, x₂⁆ - ⁅y₁, y₂⁆) +
        Complex.I ⊗ₜ[ℝ] (⁅x₁, y₂⁆ + ⁅y₁, x₂⁆) := by
    simp only [add_lie, lie_add, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, mul_one,
      Complex.I_mul_I, TensorProduct.neg_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_add]
    module
  rw [hbr]
  simp only [map_add, TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, one_smul, zero_smul, add_zero, zero_add]
  have hid : ∀ a ∈ fsH J, ∀ b : L, ⁅a, b⁆ ∈ fsH J := fun a ha b ↦ by
    rw [← lie_skew a b]; exact (fsH J).neg_mem (fsH_ideal h htwo hIII b a ha)
  exact ⟨(fsH J).sub_mem (hid x₁ hu.1 x₂) (hid y₁ hu.2 y₂),
    (fsH J).add_mem (hid x₁ hu.1 y₂) (hid y₁ hu.2 x₂)⟩

omit [FiniteDimensional ℝ L] in
private lemma pureIII_projOneZero_mem_oneZeroSub_fsH (h : IsHermitianLieAlgebra J g)
    {u : ℂ ⊗[ℝ] L} (hu : u ∈ complexSub (fsH J)) :
    projOneZero h.isComplex u ∈ oneZeroSub h.isComplex (fsH J) (fsH_J_mem h.isComplex) := by
  induction hu using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨x, hxH, rfl⟩
    rw [projOneZero_one_tmul]
    exact halfOneZeroVec_mem_oneZeroSub_iff.mpr hxH
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

omit [FiniteDimensional ℝ L] in
private lemma pureIII_repr_fsIdxV_of_mem_oneZeroSub_fsH {h : IsHermitianLieAlgebra J g}
    (F : AdmissibleFrame h) {Z : oneZeroSpace h.isComplex}
    (hZ : Z ∈ oneZeroSub h.isComplex (fsH J) (fsH_J_mem h.isComplex)) (γ : Fin F.q) :
    F.basis.repr Z (fsIdxV γ) = 0 := by
  have hspan : Z ∈ Submodule.span ℂ (Set.range fun i : Fin F.r ↦ F.basis (fsIdxH i)) := by
    rw [F.h_span]; exact hZ
  clear hZ
  induction hspan using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨i, rfl⟩
    simp [F.basis.repr_self, fsIdxH_def, fsIdxV_def]
  | zero => simp
  | add x y _ _ hx hy => simp [map_add, hx, hy]
  | smul c x _ hx => simp [map_smul, hx]

private lemma pureIII_structD_fsIdxV_any_fsIdxH {h : IsHermitianLieAlgebra J g}
    (F : AdmissibleFrame h) (htwo : IsTwoStepSolvable L) (hIII : IsPureTypeIII L J g)
    (γ : Fin F.q) (y : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) (i : Fin F.r) :
    structD h F.basis (fsIdxV γ) y (fsIdxH i) = 0 := by
  have hiH : (F.basis (fsIdxH i) : ℂ ⊗[ℝ] L) ∈ complexSub (fsH J) :=
    coe_mem_complexSub_of_mem_oneZeroSub (hSJ := fsH_J_mem h.isComplex)
      (mem_oneZeroSub_iff.mpr (F.h_mem i))
  have hbr : ⁅(F.basis (fsIdxH i) : ℂ ⊗[ℝ] L),
      TauCeti.tmulConj L (F.basis y : ℂ ⊗[ℝ] L)⁆ ∈ complexSub (fsH J) :=
    pureIII_bracket_complexSub_fsH_left h htwo hIII hiH _
  have hp := pureIII_projOneZero_mem_oneZeroSub_fsH h hbr
  rw [structD_def, pureIII_repr_fsIdxV_of_mem_oneZeroSub_fsH F hp γ, star_zero]

private lemma pureIII_structD_fsIdxH_any {h : IsHermitianLieAlgebra J g} (F : AdmissibleFrame h)
    (htwo : IsTwoStepSolvable L) (hIII : IsPureTypeIII L J g)
    (p : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) (i : Fin F.r) (q : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) :
    structD h F.basis p (fsIdxH i) q = 0 := by
  have := pureIII_isEmpty_fin_m F hIII
  rcases q with j | β | a
  · exact structD_fsIdxH F htwo p j i
  · exact structD_fsIdxV_fsIdxH F htwo p i β
  · exact IsEmpty.elim this a

/-- In pure type III, `dMat h F.basis (fsIdxH i) = 0` for all `i : Fin F.r`. -/
theorem pureIII_dMat_fsIdxH {h : IsHermitianLieAlgebra J g} (F : AdmissibleFrame h)
    (htwo : IsTwoStepSolvable L) (hIII : IsPureTypeIII L J g) (i : Fin F.r) :
    dMat h F.basis (fsIdxH i) = 0 := by
  ext p q
  rw [dMat_apply, Matrix.zero_apply]
  exact pureIII_structD_fsIdxH_any F htwo hIII p i q

private lemma pureIII_connMatA_fsIdxH {h : IsHermitianLieAlgebra J g} (F : AdmissibleFrame h)
    (htwo : IsTwoStepSolvable L) (hIII : IsPureTypeIII L J g) (i : Fin F.r) :
    connMatA h F.basis (fsIdxH i) = 0 := by
  rw [connMatA_def, pureIII_dMat_fsIdxH F htwo hIII i, Matrix.transpose_zero, Matrix.mul_zero,
    Matrix.zero_mul]

private lemma pureIII_connMatB_fsIdxH {h : IsHermitianLieAlgebra J g} (F : AdmissibleFrame h)
    (htwo : IsTwoStepSolvable L) (hIII : IsPureTypeIII L J g) (i : Fin F.r) :
    connMatB h F.basis (fsIdxH i) = 0 := by
  ext p q
  rw [connMatB_apply, Matrix.zero_apply, pureIII_structD_fsIdxH_any F htwo hIII p i q,
    star_zero, neg_zero]

/-- In pure type III, `curvMat h F.basis (fsIdxH i) y = 0` for all `i : Fin F.r` and all `y`. -/
theorem pureIII_curvMat_fsIdxH_left {h : IsHermitianLieAlgebra J g} (F : AdmissibleFrame h)
    (htwo : IsTwoStepSolvable L) (hIII : IsPureTypeIII L J g)
    (i : Fin F.r) (y : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) :
    curvMat h F.basis (fsIdxH i) y = 0 := by
  have := pureIII_isEmpty_fin_m F hIII
  rw [curvMat_def, pureIII_connMatA_fsIdxH F htwo hIII i, Matrix.zero_mul, Matrix.mul_zero,
    sub_self]
  have h1 : ∑ p : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
      star (structD h F.basis p y (fsIdxH i)) • connMatA h F.basis p = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hH : ∑ k : Fin F.r, star (structD h F.basis (fsIdxH k) y (fsIdxH i)) •
        connMatA h F.basis (fsIdxH k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [pureIII_connMatA_fsIdxH F htwo hIII k, smul_zero]
    have hV : ∑ γ : Fin F.q, star (structD h F.basis (fsIdxV γ) y (fsIdxH i)) •
        connMatA h F.basis (fsIdxV γ) = 0 :=
      Finset.sum_eq_zero fun γ _ ↦ by
        rw [pureIII_structD_fsIdxV_any_fsIdxH F htwo hIII γ y i, star_zero, zero_smul]
    have hW : ∑ a : Fin F.m, star (structD h F.basis (fsIdxW a) y (fsIdxH i)) •
        connMatA h F.basis (fsIdxW a) = 0 := Fintype.sum_empty _
    rw [hH, hV, hW, add_zero, add_zero]
  have h2 : ∑ p : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
      structD h F.basis p (fsIdxH i) y • connMatB h F.basis p = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by
      rw [pureIII_structD_fsIdxH_any F htwo hIII p i y, zero_smul]
  rw [h1, h2, zero_sub, neg_zero, add_zero]

/-- In pure type III, `curvMat h F.basis x (fsIdxH i) = 0` for all `i : Fin F.r` and all `x`. -/
theorem pureIII_curvMat_fsIdxH_right {h : IsHermitianLieAlgebra J g} (F : AdmissibleFrame h)
    (htwo : IsTwoStepSolvable L) (hIII : IsPureTypeIII L J g)
    (x : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) (i : Fin F.r) :
    curvMat h F.basis x (fsIdxH i) = 0 := by
  have := pureIII_isEmpty_fin_m F hIII
  rw [curvMat_def, pureIII_connMatB_fsIdxH F htwo hIII i, Matrix.mul_zero, Matrix.zero_mul,
    sub_self]
  have h1 : ∑ p : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
      star (structD h F.basis p (fsIdxH i) x) • connMatA h F.basis p = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by
      rw [pureIII_structD_fsIdxH_any F htwo hIII p i x, star_zero, zero_smul]
  have h2 : ∑ p : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
      structD h F.basis p x (fsIdxH i) • connMatB h F.basis p = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hH : ∑ k : Fin F.r, structD h F.basis (fsIdxH k) x (fsIdxH i) •
        connMatB h F.basis (fsIdxH k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [pureIII_connMatB_fsIdxH F htwo hIII k, smul_zero]
    have hV : ∑ γ : Fin F.q, structD h F.basis (fsIdxV γ) x (fsIdxH i) •
        connMatB h F.basis (fsIdxV γ) = 0 :=
      Finset.sum_eq_zero fun γ _ ↦ by
        rw [pureIII_structD_fsIdxV_any_fsIdxH F htwo hIII γ x i, zero_smul]
    have hW : ∑ a : Fin F.m, structD h F.basis (fsIdxW a) x (fsIdxH i) •
        connMatB h F.basis (fsIdxW a) = 0 := Fintype.sum_empty _
    rw [hH, hV, hW, add_zero, add_zero]
  rw [h1, h2, zero_sub, neg_zero, add_zero]

/-- Under unimodularity and nonabelianness in pure type III, `𝔥 = fsH J ≠ ⊥`. -/
theorem fsH_ne_bot_of_isPureTypeIII [LieAlgebra.IsUnimodular ℝ L]
    (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hIII : IsPureTypeIII L J g) (hnonab : ¬ IsLieAbelian L) :
    fsH J ≠ ⊥ := by
  intro hH
  obtain ⟨F⟩ := exists_admissibleFrame h
  have hr0 : F.r = 0 := F.r_eq_zero_iff.mpr hH
  have hm0 : F.m = 0 := pureIII_m_eq_zero F hIII
  have hre : IsEmpty (Fin F.r) := ⟨fun i ↦ Nat.not_lt_zero i.1 (hr0 ▸ i.isLt)⟩
  have hme : IsEmpty (Fin F.m) := ⟨fun a ↦ Nat.not_lt_zero a.1 (hm0 ▸ a.isLt)⟩
  have hunim := (isUnimodular_iff_sum_structC_add_structD h F.basis).mp inferInstance
  have htr : ∀ α : Fin F.q, Matrix.trace (vMatL F α) = 0 := fun α ↦ by
    have h0 := hunim (fsIdxV α)
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h0
    have h0R : ∑ i : Fin F.r, (structC h F.basis (fsIdxH i) (fsIdxV α) (fsIdxH i) +
        structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxH i)) = 0 := Fintype.sum_empty _
    have h0M : ∑ a : Fin F.m, (structC h F.basis (fsIdxW a) (fsIdxV α) (fsIdxW a) +
        structD h F.basis (fsIdxW a) (fsIdxV α) (fsIdxW a)) = 0 := Fintype.sum_empty _
    rw [h0R, h0M, zero_add, add_zero] at h0
    have hsum : Complex.I * ((Matrix.trace (vMatL F α) : ℝ) : ℂ) = 0 := by
      calc Complex.I * ((Matrix.trace (vMatL F α) : ℝ) : ℂ)
          = ∑ γ : Fin F.q, Complex.I * (vStructA F α γ γ : ℂ) := by
            rw [Matrix.trace, Complex.ofReal_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun γ _ ↦ by rw [Matrix.diag_apply, vMatL_apply]
        _ = ∑ γ : Fin F.q, (structC h F.basis (fsIdxV γ) (fsIdxV α) (fsIdxV γ) +
              structD h F.basis (fsIdxV γ) (fsIdxV α) (fsIdxV γ)) :=
            Finset.sum_congr rfl fun γ _ ↦ by
              rw [structC_fsIdxV, zero_add, structD_fsIdxV_middle_eq F htwo α γ γ]
        _ = 0 := h0
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left Complex.I_ne_zero)
  have hV := fsV_ne_bot_of_isPureTypeIII h htwo hIII hnonab
  obtain ⟨y, _, _, hy_pos⟩ :=
    exists_vMatL_idempotent_of_sq_eq_top F htwo hV (pureIII_vPow_two_eq_top F htwo hIII)
  have htr_y : Matrix.trace (∑ α : Fin F.q, y α • vMatL F α) = 0 := by
    rw [Matrix.trace_sum]
    exact Finset.sum_eq_zero fun α _ ↦ by rw [Matrix.trace_smul, smul_eq_mul, htr α, mul_zero]
  linarith

/-- Lemma 4.2 (`lem:pureIII-zero`): under unimodularity and nonabelianness in pure type III,
`𝔥 ≠ ⊥`, and for any admissible frame `F`, `𝒟_i = 0` and `R_{i\bar y} = R_{x\bar i} = 0` for all
`i : Fin F.r` and `x, y`. -/
theorem lem_pureIII_zero [LieAlgebra.IsUnimodular ℝ L]
    (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hIII : IsPureTypeIII L J g) (hnonab : ¬ IsLieAbelian L) (F : AdmissibleFrame h) :
    fsH J ≠ ⊥ ∧ ∀ i : Fin F.r, dMat h F.basis (fsIdxH i) = 0 ∧
      ∀ x y : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
        curvMat h F.basis (fsIdxH i) y = 0 ∧ curvMat h F.basis x (fsIdxH i) = 0 :=
  ⟨fsH_ne_bot_of_isPureTypeIII h htwo hIII hnonab, fun i ↦
    ⟨pureIII_dMat_fsIdxH F htwo hIII i, fun x y ↦
      ⟨pureIII_curvMat_fsIdxH_left F htwo hIII i y,
       pureIII_curvMat_fsIdxH_right F htwo hIII x i⟩⟩⟩

end PureIIILemma

section PureIIITheorem

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
variable {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}

private lemma sum_vStructA_smul_vMatL {h : IsHermitianLieAlgebra J g} (F : AdmissibleFrame h)
    (htwo : IsTwoStepSolvable L) (α β : Fin F.q) :
    ∑ γ : Fin F.q, vStructA F α β γ • vMatL F γ = vMatL F α * vMatL F β := by
  ext δ ε
  have hassoc := congrArg (fun v ↦ F.vBasis.repr v δ)
    (vMul_assoc F htwo (F.vBasis α) (F.vBasis β) (F.vBasis ε))
  have hlhs : F.vBasis.repr (vMul F (vMul F (F.vBasis α) (F.vBasis β)) (F.vBasis ε)) δ =
      (∑ γ : Fin F.q, vStructA F α β γ • vMatL F γ) δ ε := by
    rw [vMul_basis, map_sum, LinearMap.sum_apply, map_sum, Finset.sum_apply']
    simp only [LinearMap.smul_apply, map_smul, vMul_basis, map_sum, Finset.sum_apply',
      Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.sum_apply,
      Matrix.smul_apply, vMatL_apply]
  have hrhs : F.vBasis.repr (vMul F (F.vBasis α) (vMul F (F.vBasis β) (F.vBasis ε))) δ =
      (vMatL F α * vMatL F β) δ ε := by
    rw [vMul_basis, map_sum, map_sum, Finset.sum_apply']
    simp only [map_smul, vMul_basis, map_sum, Finset.sum_apply', Finsupp.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, vMatL_apply]
    exact Finset.sum_congr rfl fun γ _ ↦ mul_comm _ _
  exact hlhs.symm.trans (hassoc.trans hrhs)

private noncomputable def pureIII_U {h : IsHermitianLieAlgebra J g} (F : AdmissibleFrame h)
    (α : Fin F.q) : Matrix (Fin F.q) (Fin F.r) ℂ :=
  Matrix.of fun γ i ↦ structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxV γ)

omit [FiniteDimensional ℝ L] in
private lemma pureIII_U_apply {h : IsHermitianLieAlgebra J g} (F : AdmissibleFrame h)
    (α : Fin F.q) (γ : Fin F.q) (i : Fin F.r) :
    pureIII_U F α γ i = structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxV γ) := rfl

private noncomputable def pureIII_p {h : IsHermitianLieAlgebra J g} (F : AdmissibleFrame h)
    (γ : Fin F.q) : ℂ :=
  ∑ i : Fin F.r, structD h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxH i)

private lemma pureIII_connMatA_fsIdxV_fsIdxH_fsIdxH {h : IsHermitianLieAlgebra J g}
    (F : AdmissibleFrame h) (hIII : IsPureTypeIII L J g) (α : Fin F.q) (i j : Fin F.r) :
    connMatA h F.basis (fsIdxV α) (fsIdxH i) (fsIdxH j) =
      structD h F.basis (fsIdxH j) (fsIdxV α) (fsIdxH i) := by
  have := pureIII_isEmpty_fin_m F hIII
  rw [connMatA_def, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hH : ∑ k : Fin F.r,
      (((metricMat h F.basis)ᵀ)⁻¹ * (dMat h F.basis (fsIdxV α))ᵀ) (fsIdxH i) (fsIdxH k) *
        (metricMat h F.basis)ᵀ (fsIdxH k) (fsIdxH j) =
      structD h F.basis (fsIdxH j) (fsIdxV α) (fsIdxH i) := by
    have hterm : ∀ k : Fin F.r,
        (((metricMat h F.basis)ᵀ)⁻¹ * (dMat h F.basis (fsIdxV α))ᵀ) (fsIdxH i) (fsIdxH k) *
          (metricMat h F.basis)ᵀ (fsIdxH k) (fsIdxH j) =
        if k = j then
          (((metricMat h F.basis)ᵀ)⁻¹ * (dMat h F.basis (fsIdxV α))ᵀ) (fsIdxH i) (fsIdxH j)
        else 0 := fun k ↦ by
      rw [Matrix.transpose_apply, metricMat_fsIdxH_fsIdxH F j k]
      by_cases hkj : k = j
      · subst hkj; simp
      · have hjk : j ≠ k := Ne.symm hkj; simp [hkj, hjk]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hV : ∑ γ : Fin F.q, ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxH i) (fsIdxV γ) *
        (dMat h F.basis (fsIdxV α))ᵀ (fsIdxV γ) (fsIdxH j) = 0 := by simp
    have hW : ∑ a : Fin F.m, ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxH i) (fsIdxW a) *
        (dMat h F.basis (fsIdxV α))ᵀ (fsIdxW a) (fsIdxH j) = 0 := Fintype.sum_empty _
    rw [hV, hW, add_zero, add_zero]
    simp [ite_mul]
  have hV : ∑ γ : Fin F.q,
      (((metricMat h F.basis)ᵀ)⁻¹ * (dMat h F.basis (fsIdxV α))ᵀ) (fsIdxH i) (fsIdxV γ) *
        (metricMat h F.basis)ᵀ (fsIdxV γ) (fsIdxH j) = 0 :=
    Finset.sum_eq_zero fun γ _ ↦ by
      rw [Matrix.transpose_apply, metricMat_fsIdxH_fsIdxV, mul_zero]
  have hW : ∑ a : Fin F.m,
      (((metricMat h F.basis)ᵀ)⁻¹ * (dMat h F.basis (fsIdxV α))ᵀ) (fsIdxH i) (fsIdxW a) *
        (metricMat h F.basis)ᵀ (fsIdxW a) (fsIdxH j) = 0 := Fintype.sum_empty _
  rw [hH, hV, hW, add_zero, add_zero]

private lemma pureIII_connMatA_fsIdxV_fsIdxH_fsIdxV {h : IsHermitianLieAlgebra J g}
    (F : AdmissibleFrame h) (htwo : IsTwoStepSolvable L) (hIII : IsPureTypeIII L J g)
    (α : Fin F.q) (i : Fin F.r) (β : Fin F.q) :
    connMatA h F.basis (fsIdxV α) (fsIdxH i) (fsIdxV β) = 0 := by
  have := pureIII_isEmpty_fin_m F hIII
  rw [connMatA_def, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hH : ∑ k : Fin F.r,
      (((metricMat h F.basis)ᵀ)⁻¹ * (dMat h F.basis (fsIdxV α))ᵀ) (fsIdxH i) (fsIdxH k) *
        (metricMat h F.basis)ᵀ (fsIdxH k) (fsIdxV β) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [Matrix.transpose_apply, metricMat_fsIdxV_fsIdxH, mul_zero]
  have hV : ∑ γ : Fin F.q,
      (((metricMat h F.basis)ᵀ)⁻¹ * (dMat h F.basis (fsIdxV α))ᵀ) (fsIdxH i) (fsIdxV γ) *
        (metricMat h F.basis)ᵀ (fsIdxV γ) (fsIdxV β) = 0 :=
    Finset.sum_eq_zero fun γ _ ↦ by
      have h0 : (((metricMat h F.basis)ᵀ)⁻¹ * (dMat h F.basis (fsIdxV α))ᵀ)
          (fsIdxH i) (fsIdxV γ) = 0 := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
        have h1 : ∑ k : Fin F.r, ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxH i) (fsIdxH k) *
            (dMat h F.basis (fsIdxV α))ᵀ (fsIdxH k) (fsIdxV γ) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            rw [Matrix.transpose_apply, dMat_apply,
              pureIII_structD_fsIdxV_any_fsIdxH F htwo hIII γ (fsIdxV α) k, mul_zero]
        have h2 : ∑ δ : Fin F.q, ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxH i) (fsIdxV δ) *
            (dMat h F.basis (fsIdxV α))ᵀ (fsIdxV δ) (fsIdxV γ) = 0 := by simp
        have h3 : ∑ a : Fin F.m, ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxH i) (fsIdxW a) *
            (dMat h F.basis (fsIdxV α))ᵀ (fsIdxW a) (fsIdxV γ) = 0 := Fintype.sum_empty _
        rw [h1, h2, h3, add_zero, add_zero]
      rw [h0, zero_mul]
  have hW : ∑ a : Fin F.m,
      (((metricMat h F.basis)ᵀ)⁻¹ * (dMat h F.basis (fsIdxV α))ᵀ) (fsIdxH i) (fsIdxW a) *
        (metricMat h F.basis)ᵀ (fsIdxW a) (fsIdxV β) = 0 := Fintype.sum_empty _
  rw [hH, hV, hW, add_zero, add_zero]

private lemma pureIII_connMatA_fsIdxV_fsIdxV_fsIdxH {h : IsHermitianLieAlgebra J g}
    (F : AdmissibleFrame h) (hIII : IsPureTypeIII L J g)
    (α : Fin F.q) (γ : Fin F.q) (j : Fin F.r) :
    connMatA h F.basis (fsIdxV α) (fsIdxV γ) (fsIdxH j) =
      (((vGram F)ᵀ)⁻¹ * pureIII_U F α) γ j := by
  have := pureIII_isEmpty_fin_m F hIII
  rw [connMatA_def, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hH : ∑ k : Fin F.r,
      (((metricMat h F.basis)ᵀ)⁻¹ * (dMat h F.basis (fsIdxV α))ᵀ) (fsIdxV γ) (fsIdxH k) *
        (metricMat h F.basis)ᵀ (fsIdxH k) (fsIdxH j) =
      (((vGram F)ᵀ)⁻¹ * pureIII_U F α) γ j := by
    have hterm : ∀ k : Fin F.r,
        (((metricMat h F.basis)ᵀ)⁻¹ * (dMat h F.basis (fsIdxV α))ᵀ) (fsIdxV γ) (fsIdxH k) *
          (metricMat h F.basis)ᵀ (fsIdxH k) (fsIdxH j) =
        if k = j then
          (((metricMat h F.basis)ᵀ)⁻¹ * (dMat h F.basis (fsIdxV α))ᵀ) (fsIdxV γ) (fsIdxH j)
        else 0 := fun k ↦ by
      rw [Matrix.transpose_apply, metricMat_fsIdxH_fsIdxH F j k]
      by_cases hkj : k = j
      · subst hkj; simp
      · have hjk : j ≠ k := Ne.symm hkj; simp [hkj, hjk]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : ∑ k : Fin F.r, ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxV γ) (fsIdxH k) *
        (dMat h F.basis (fsIdxV α))ᵀ (fsIdxH k) (fsIdxH j) = 0 := by simp
    have h2 : ∑ δ : Fin F.q, ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxV γ) (fsIdxV δ) *
        (dMat h F.basis (fsIdxV α))ᵀ (fsIdxV δ) (fsIdxH j) =
        (((vGram F)ᵀ)⁻¹ * pureIII_U F α) γ j := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun δ _ ↦ by
        rw [metricMat_transpose_inv_fsIdxV_fsIdxV, Matrix.transpose_apply, dMat_apply,
          ← pureIII_U_apply]
    have h3 : ∑ a : Fin F.m, ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxV γ) (fsIdxW a) *
        (dMat h F.basis (fsIdxV α))ᵀ (fsIdxW a) (fsIdxH j) = 0 := Fintype.sum_empty _
    rw [h1, h2, h3, zero_add, add_zero]
  have hV : ∑ δ : Fin F.q,
      (((metricMat h F.basis)ᵀ)⁻¹ * (dMat h F.basis (fsIdxV α))ᵀ) (fsIdxV γ) (fsIdxV δ) *
        (metricMat h F.basis)ᵀ (fsIdxV δ) (fsIdxH j) = 0 :=
    Finset.sum_eq_zero fun δ _ ↦ by
      rw [Matrix.transpose_apply, metricMat_fsIdxH_fsIdxV, mul_zero]
  have hW : ∑ a : Fin F.m,
      (((metricMat h F.basis)ᵀ)⁻¹ * (dMat h F.basis (fsIdxV α))ᵀ) (fsIdxV γ) (fsIdxW a) *
        (metricMat h F.basis)ᵀ (fsIdxW a) (fsIdxH j) = 0 := Fintype.sum_empty _
  rw [hH, hV, hW, add_zero, add_zero]

private lemma pureIII_trace_curvMat_fsIdxV_eq {h : IsHermitianLieAlgebra J g}
    (F : AdmissibleFrame h) (htwo : IsTwoStepSolvable L) (hIII : IsPureTypeIII L J g)
    (α β : Fin F.q) :
    ∑ i : Fin F.r, curvMat h F.basis (fsIdxV α) (fsIdxV β) (fsIdxH i) (fsIdxH i) =
      Matrix.trace ((pureIII_U F β)ᴴ * ((vGram F)ᵀ)⁻¹ * pureIII_U F α) +
        Complex.I * ∑ γ : Fin F.q,
          (vStructA F α β γ : ℂ) * (pureIII_p F γ - star (pureIII_p F γ)) := by
  have := pureIII_isEmpty_fin_m F hIII
  have hterm : ∀ i : Fin F.r,
      curvMat h F.basis (fsIdxV α) (fsIdxV β) (fsIdxH i) (fsIdxH i) =
      (∑ k : Fin F.r, structD h F.basis (fsIdxH k) (fsIdxV α) (fsIdxH i) *
        (-star (structD h F.basis (fsIdxH k) (fsIdxV β) (fsIdxH i)))) -
      (∑ k : Fin F.r, (-star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxH k))) *
        structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxH k)) +
      ((pureIII_U F β)ᴴ * ((vGram F)ᵀ)⁻¹ * pureIII_U F α) i i +
      Complex.I * ∑ γ : Fin F.q, (vStructA F α β γ : ℂ) *
        structD h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxH i) -
      Complex.I * ∑ γ : Fin F.q, (vStructA F α β γ : ℂ) *
        star (structD h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxH i)) := fun i ↦ by
    rw [curvMat_def]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hAB : (connMatA h F.basis (fsIdxV α) * connMatB h F.basis (fsIdxV β))
          (fsIdxH i) (fsIdxH i) =
        ∑ k : Fin F.r, structD h F.basis (fsIdxH k) (fsIdxV α) (fsIdxH i) *
          (-star (structD h F.basis (fsIdxH k) (fsIdxV β) (fsIdxH i))) := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hV : ∑ γ : Fin F.q, connMatA h F.basis (fsIdxV α) (fsIdxH i) (fsIdxV γ) *
          connMatB h F.basis (fsIdxV β) (fsIdxV γ) (fsIdxH i) = 0 :=
        Finset.sum_eq_zero fun γ _ ↦ by
          rw [pureIII_connMatA_fsIdxV_fsIdxH_fsIdxV F htwo hIII α i γ, zero_mul]
      have hW : ∑ a : Fin F.m, connMatA h F.basis (fsIdxV α) (fsIdxH i) (fsIdxW a) *
          connMatB h F.basis (fsIdxV β) (fsIdxW a) (fsIdxH i) = 0 := Fintype.sum_empty _
      rw [hV, hW, add_zero, add_zero]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [pureIII_connMatA_fsIdxV_fsIdxH_fsIdxH F hIII α i k, connMatB_apply]
    have hBA : (connMatB h F.basis (fsIdxV β) * connMatA h F.basis (fsIdxV α))
          (fsIdxH i) (fsIdxH i) =
        (∑ k : Fin F.r, (-star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxH k))) *
          structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxH k)) -
        ((pureIII_U F β)ᴴ * ((vGram F)ᵀ)⁻¹ * pureIII_U F α) i i := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hH : ∑ k : Fin F.r, connMatB h F.basis (fsIdxV β) (fsIdxH i) (fsIdxH k) *
          connMatA h F.basis (fsIdxV α) (fsIdxH k) (fsIdxH i) =
          ∑ k : Fin F.r, (-star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxH k))) *
            structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxH k) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [connMatB_apply, pureIII_connMatA_fsIdxV_fsIdxH_fsIdxH F hIII α k i]
      have hV : ∑ γ : Fin F.q, connMatB h F.basis (fsIdxV β) (fsIdxH i) (fsIdxV γ) *
          connMatA h F.basis (fsIdxV α) (fsIdxV γ) (fsIdxH i) =
          -((pureIII_U F β)ᴴ * ((vGram F)ᵀ)⁻¹ * pureIII_U F α) i i := by
        rw [Matrix.mul_assoc, Matrix.mul_apply, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun γ _ ↦ by
          rw [connMatB_apply, pureIII_connMatA_fsIdxV_fsIdxV_fsIdxH F hIII α γ i,
            Matrix.conjTranspose_apply, pureIII_U_apply, neg_mul]
      have hW : ∑ a : Fin F.m, connMatB h F.basis (fsIdxV β) (fsIdxH i) (fsIdxW a) *
          connMatA h F.basis (fsIdxV α) (fsIdxW a) (fsIdxH i) = 0 := Fintype.sum_empty _
      rw [hH, hV, hW, add_zero, ← sub_eq_add_neg]
    have hT3 : ∑ p : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
        star (structD h F.basis p (fsIdxV β) (fsIdxV α)) *
          connMatA h F.basis p (fsIdxH i) (fsIdxH i) =
        -Complex.I * ∑ γ : Fin F.q, (vStructA F α β γ : ℂ) *
          structD h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxH i) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have h1 : ∑ k : Fin F.r, star (structD h F.basis (fsIdxH k) (fsIdxV β) (fsIdxV α)) *
          connMatA h F.basis (fsIdxH k) (fsIdxH i) (fsIdxH i) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rw [pureIII_connMatA_fsIdxH F htwo hIII k, Matrix.zero_apply, mul_zero]
      have h2 : ∑ γ : Fin F.q, star (structD h F.basis (fsIdxV γ) (fsIdxV β) (fsIdxV α)) *
          connMatA h F.basis (fsIdxV γ) (fsIdxH i) (fsIdxH i) =
          -Complex.I * ∑ γ : Fin F.q, (vStructA F α β γ : ℂ) *
            structD h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxH i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun γ _ ↦ by
          rw [structD_fsIdxV_middle_eq F htwo β α γ, vStructA_comm F htwo β α γ,
            pureIII_connMatA_fsIdxV_fsIdxH_fsIdxH F hIII γ i i]
          simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
          ring
      have h3 : ∑ a : Fin F.m, star (structD h F.basis (fsIdxW a) (fsIdxV β) (fsIdxV α)) *
          connMatA h F.basis (fsIdxW a) (fsIdxH i) (fsIdxH i) = 0 := Fintype.sum_empty _
      rw [h1, h2, h3, zero_add, add_zero]
    have hT4 : ∑ p : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
        structD h F.basis p (fsIdxV α) (fsIdxV β) *
          connMatB h F.basis p (fsIdxH i) (fsIdxH i) =
        -Complex.I * ∑ γ : Fin F.q, (vStructA F α β γ : ℂ) *
          star (structD h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxH i)) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have h1 : ∑ k : Fin F.r, structD h F.basis (fsIdxH k) (fsIdxV α) (fsIdxV β) *
          connMatB h F.basis (fsIdxH k) (fsIdxH i) (fsIdxH i) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rw [pureIII_connMatB_fsIdxH F htwo hIII k, Matrix.zero_apply, mul_zero]
      have h2 : ∑ γ : Fin F.q, structD h F.basis (fsIdxV γ) (fsIdxV α) (fsIdxV β) *
          connMatB h F.basis (fsIdxV γ) (fsIdxH i) (fsIdxH i) =
          -Complex.I * ∑ γ : Fin F.q, (vStructA F α β γ : ℂ) *
            star (structD h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxH i)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun γ _ ↦ by
          rw [structD_fsIdxV_middle_eq F htwo α β γ, connMatB_apply]
          ring
      have h3 : ∑ a : Fin F.m, structD h F.basis (fsIdxW a) (fsIdxV α) (fsIdxV β) *
          connMatB h F.basis (fsIdxW a) (fsIdxH i) (fsIdxH i) = 0 := Fintype.sum_empty _
      rw [h1, h2, h3, zero_add, add_zero]
    rw [hAB, hBA, hT3, hT4]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hcancel : (∑ i : Fin F.r, ∑ k : Fin F.r, structD h F.basis (fsIdxH k) (fsIdxV α) (fsIdxH i) *
        (-star (structD h F.basis (fsIdxH k) (fsIdxV β) (fsIdxH i)))) -
      (∑ i : Fin F.r, ∑ k : Fin F.r, (-star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxH k))) *
        structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxH k)) = 0 := by
    rw [sub_eq_zero, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have htrU : ∑ i : Fin F.r, ((pureIII_U F β)ᴴ * ((vGram F)ᵀ)⁻¹ * pureIII_U F α) i i =
      Matrix.trace ((pureIII_U F β)ᴴ * ((vGram F)ᵀ)⁻¹ * pureIII_U F α) := rfl
  have hp1 : ∑ i : Fin F.r, Complex.I * ∑ γ : Fin F.q, (vStructA F α β γ : ℂ) *
        structD h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxH i) =
      Complex.I * ∑ γ : Fin F.q, (vStructA F α β γ : ℂ) * pureIII_p F γ := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1; exact Finset.sum_congr rfl fun γ _ ↦ by rw [← Finset.mul_sum, pureIII_p]
  have hp2 : ∑ i : Fin F.r, Complex.I * ∑ γ : Fin F.q, (vStructA F α β γ : ℂ) *
        star (structD h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxH i)) =
      Complex.I * ∑ γ : Fin F.q, (vStructA F α β γ : ℂ) * star (pureIII_p F γ) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun γ _ ↦ by
      rw [← Finset.mul_sum, pureIII_p, star_sum]
  rw [hcancel, zero_add, htrU, hp1, hp2, add_sub_assoc]
  congr 1
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun γ _ ↦ by rw [mul_sub]

private lemma pureIII_unimodular_p_diff [LieAlgebra.IsUnimodular ℝ L]
    {h : IsHermitianLieAlgebra J g} (F : AdmissibleFrame h)
    (htwo : IsTwoStepSolvable L) (hIII : IsPureTypeIII L J g) (γ : Fin F.q) :
    Complex.I * (pureIII_p F γ - star (pureIII_p F γ)) = ((Matrix.trace (vMatL F γ) : ℝ) : ℂ) := by
  have hme := pureIII_isEmpty_fin_m F hIII
  have hunim := (isUnimodular_iff_sum_structC_add_structD h F.basis).mp inferInstance (fsIdxV γ)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hunim
  have hW : ∑ a : Fin F.m, (structC h F.basis (fsIdxW a) (fsIdxV γ) (fsIdxW a) +
      structD h F.basis (fsIdxW a) (fsIdxV γ) (fsIdxW a)) = 0 := Fintype.sum_empty _
  have hH : ∑ i : Fin F.r, (structC h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxH i) +
      structD h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxH i)) =
      pureIII_p F γ - star (pureIII_p F γ) := by
    rw [pureIII_p, star_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [structC_fsIdxH_fsIdxV F htwo i i γ]; ring
  have hV : ∑ δ : Fin F.q, (structC h F.basis (fsIdxV δ) (fsIdxV γ) (fsIdxV δ) +
      structD h F.basis (fsIdxV δ) (fsIdxV γ) (fsIdxV δ)) =
      Complex.I * ((Matrix.trace (vMatL F γ) : ℝ) : ℂ) := by
    rw [Matrix.trace, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun δ _ ↦ by
      rw [structC_fsIdxV, zero_add, structD_fsIdxV_middle_eq F htwo γ δ δ, Matrix.diag_apply,
        vMatL_apply]
  rw [hH, hV, hW, add_zero] at hunim
  have hmul := congrArg (Complex.I * ·) hunim
  rw [mul_zero, mul_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul] at hmul
  exact sub_eq_zero.mp (by linear_combination hmul)

private lemma pureIII_trace_conjTranspose_mul_posDef_mul_nonneg {r q : ℕ}
    {M : Matrix (Fin q) (Fin q) ℂ} (hM : M.PosDef) (U : Matrix (Fin q) (Fin r) ℂ) :
    0 ≤ (Matrix.trace (Uᴴ * M * U)).re := by
  have hps := hM.posSemidef
  have hdiag : ∀ i : Fin r,
      (Uᴴ * M * U) i i = (star fun γ ↦ U γ i) ⬝ᵥ (M *ᵥ fun γ ↦ U γ i) := fun i ↦ by
    rw [Matrix.mul_assoc, Matrix.mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Matrix.conjTranspose_apply, Pi.star_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Matrix.diag_apply, hdiag i]
  exact (Complex.le_def.mp (hps.dotProduct_mulVec_nonneg fun γ ↦ U γ i)).1

end PureIIITheorem

/-- Theorem 4.3 (`thm:pureIII`): a nonabelian unimodular two-step solvable Hermitian Lie algebra
of pure type III cannot have constant Chern holomorphic sectional curvature. -/
theorem thm_pureIII {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsUnimodular ℝ L] {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hIII : IsPureTypeIII L J g) (hnonab : ¬ IsLieAbelian L) :
    ¬ HasConstantChernHSC h := by
  rintro ⟨c, hc⟩
  obtain ⟨F⟩ := exists_admissibleFrame h
  obtain ⟨hHne, hlem⟩ := lem_pureIII_zero h htwo hIII hnonab F
  have hr_pos : 0 < F.r := F.r_pos_iff.mpr hHne
  let i₀ : Fin F.r := ⟨0, hr_pos⟩
  have hR0 : chernCurv4 h (F.basis (fsIdxH i₀)) (F.basis (fsIdxH i₀))
      (F.basis (fsIdxH i₀)) (F.basis (fsIdxH i₀)) = 0 := by
    rw [chernCurv4_basis, (hlem i₀).2 (fsIdxH i₀) (fsIdxH i₀) |>.1, Matrix.mul_zero,
      Matrix.zero_apply]
  have hc0 : c = 0 := by
    have hZ := hc (F.basis (fsIdxH i₀)) (F.basis.ne_zero (fsIdxH i₀))
    rw [chernHSC_def, hR0, Complex.zero_re, zero_div] at hZ
    exact hZ.symm
  have hsymm : ∀ Z W U V : oneZeroSpace h.isComplex, symmChernCurv4 h Z W U V = 0 := by
    intro Z W U V
    have hp := (hasConstChernHSC_iff_symmChernCurv4 h c).mp hc Z W U V
    rw [hc0, zero_div, Complex.ofReal_zero, zero_mul] at hp
    exact hp
  have hcurv_eq0 : ∀ α β : Fin F.q, ∀ i j : Fin F.r,
      curvMat h F.basis (fsIdxV α) (fsIdxV β) (fsIdxH j) (fsIdxH i) = 0 := by
    intro α β i j
    have h4sym := hsymm (F.basis (fsIdxV α)) (F.basis (fsIdxV β))
      (F.basis (fsIdxH i)) (F.basis (fsIdxH j))
    rw [symmChernCurv4_def] at h4sym
    have h4_eq0 : chernCurv4 h (F.basis (fsIdxV α)) (F.basis (fsIdxV β))
        (F.basis (fsIdxH i)) (F.basis (fsIdxH j)) = 0 := by
      have ht1 : chernCurv4 h (F.basis (fsIdxH i)) (F.basis (fsIdxV β))
          (F.basis (fsIdxV α)) (F.basis (fsIdxH j)) = 0 := by
        rw [chernCurv4_basis, (hlem i).2 (fsIdxV α) (fsIdxV β) |>.1, Matrix.mul_zero,
          Matrix.zero_apply]
      have ht2 : chernCurv4 h (F.basis (fsIdxV α)) (F.basis (fsIdxH j))
          (F.basis (fsIdxH i)) (F.basis (fsIdxV β)) = 0 := by
        rw [chernCurv4_basis, (hlem j).2 (fsIdxV α) (fsIdxV β) |>.2, Matrix.mul_zero,
          Matrix.zero_apply]
      have ht3 : chernCurv4 h (F.basis (fsIdxH i)) (F.basis (fsIdxH j))
          (F.basis (fsIdxV α)) (F.basis (fsIdxV β)) = 0 := by
        rw [chernCurv4_basis, (hlem i).2 (fsIdxV α) (fsIdxH j) |>.1, Matrix.mul_zero,
          Matrix.zero_apply]
      rw [ht1, ht2, ht3, add_zero, add_zero, add_zero] at h4sym
      exact (mul_eq_zero.mp h4sym).resolve_left (inv_ne_zero (by norm_num))
    rw [chernCurv4_basis, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type] at h4_eq0
    have hme := pureIII_isEmpty_fin_m F hIII
    have hH : ∑ k : Fin F.r, (metricMat h F.basis)ᵀ (fsIdxH j) (fsIdxH k) *
        curvMat h F.basis (fsIdxV α) (fsIdxV β) (fsIdxH k) (fsIdxH i) =
        curvMat h F.basis (fsIdxV α) (fsIdxV β) (fsIdxH j) (fsIdxH i) := by
      simp_rw [Matrix.transpose_apply, metricMat_fsIdxH_fsIdxH F, ite_mul, one_mul, zero_mul]
      simp [Finset.sum_ite_eq']
    have hV : ∑ γ : Fin F.q, (metricMat h F.basis)ᵀ (fsIdxH j) (fsIdxV γ) *
        curvMat h F.basis (fsIdxV α) (fsIdxV β) (fsIdxV γ) (fsIdxH i) = 0 := by
      simp only [Matrix.transpose_apply, metricMat_fsIdxV_fsIdxH F, zero_mul,
        Finset.sum_const_zero]
    have hW : ∑ a : Fin F.m, (metricMat h F.basis)ᵀ (fsIdxH j) (fsIdxW a) *
        curvMat h F.basis (fsIdxV α) (fsIdxV β) (fsIdxW a) (fsIdxH i) = 0 := Fintype.sum_empty _
    rwa [hH, hV, hW, add_zero, add_zero] at h4_eq0
  have heq28 : ∀ α β : Fin F.q,
      ((Matrix.trace (vMatL F α * vMatL F β) : ℝ) : ℂ) +
        Matrix.trace ((pureIII_U F β)ᴴ * ((vGram F)ᵀ)⁻¹ * pureIII_U F α) = 0 := by
    intro α β
    have htr0 : ∑ i : Fin F.r,
        curvMat h F.basis (fsIdxV α) (fsIdxV β) (fsIdxH i) (fsIdxH i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hcurv_eq0 α β i i
    rw [pureIII_trace_curvMat_fsIdxV_eq F htwo hIII α β] at htr0
    have hsub_tr : ∑ γ : Fin F.q, (vStructA F α β γ : ℂ) *
        (Complex.I * (pureIII_p F γ - star (pureIII_p F γ))) =
        ((Matrix.trace (vMatL F α * vMatL F β) : ℝ) : ℂ) := by
      rw [← sum_vStructA_smul_vMatL F htwo α β, Matrix.trace_sum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun γ _ ↦ by
        rw [pureIII_unimodular_p_diff F htwo hIII γ, Matrix.trace_smul, smul_eq_mul,
          Complex.ofReal_mul]
    have hcomm : Complex.I * ∑ γ : Fin F.q,
        (vStructA F α β γ : ℂ) * (pureIII_p F γ - star (pureIII_p F γ)) =
        ∑ γ : Fin F.q, (vStructA F α β γ : ℂ) *
          (Complex.I * (pureIII_p F γ - star (pureIII_p F γ))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun γ _ ↦ by ring
    rw [hcomm, hsub_tr] at htr0
    linear_combination htr0
  have hV := fsV_ne_bot_of_isPureTypeIII h htwo hIII hnonab
  obtain ⟨y, hy_sq, _, hy_pos⟩ :=
    exists_vMatL_idempotent_of_sq_eq_top F htwo hV (pureIII_vPow_two_eq_top F htwo hIII)
  let Ly : Matrix (Fin F.q) (Fin F.q) ℝ := ∑ α : Fin F.q, y α • vMatL F α
  let Uy : Matrix (Fin F.q) (Fin F.r) ℂ := ∑ α : Fin F.q, (y α : ℂ) • pureIII_U F α
  have heq29 : ((Matrix.trace (Ly * Ly) : ℝ) : ℂ) +
      Matrix.trace (Uyᴴ * ((vGram F)ᵀ)⁻¹ * Uy) = 0 := by
    have hL_sum : ((Matrix.trace (Ly * Ly) : ℝ) : ℂ) =
        ∑ α : Fin F.q, ∑ β : Fin F.q,
          ((y α : ℂ) * (y β : ℂ)) * ((Matrix.trace (vMatL F α * vMatL F β) : ℝ) : ℂ) := by
      dsimp only [Ly]
      rw [Finset.sum_mul, Matrix.trace_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum, Matrix.trace_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_mul]
    have hU_sum : Matrix.trace (Uyᴴ * ((vGram F)ᵀ)⁻¹ * Uy) =
        ∑ α : Fin F.q, ∑ β : Fin F.q,
          ((y α : ℂ) * (y β : ℂ)) *
            Matrix.trace ((pureIII_U F β)ᴴ * ((vGram F)ᵀ)⁻¹ * pureIII_U F α) := by
      have hUy_conj : Uyᴴ = ∑ β : Fin F.q, (y β : ℂ) • (pureIII_U F β)ᴴ := by
        simp only [Uy, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal]
      rw [hUy_conj, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul]
      ring
    rw [hL_sum, hU_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    rw [← mul_add, heq28 α β, mul_zero]
  have hre := congrArg Complex.re heq29
  rw [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
  have hnonneg : 0 ≤ (Matrix.trace (Uyᴴ * ((vGram F)ᵀ)⁻¹ * Uy)).re :=
    pureIII_trace_conjTranspose_mul_posDef_mul_nonneg (vGram_transpose_inv_posDef F) Uy
  have hLy_le : Matrix.trace (Ly * Ly) ≤ 0 := by linarith
  have hLy_eq : Ly * Ly = Ly := hy_sq
  rw [hLy_eq] at hLy_le
  exact lt_irrefl 0 (lt_of_lt_of_le hy_pos hLy_le)

end Papers.arxiv_2610_34820
