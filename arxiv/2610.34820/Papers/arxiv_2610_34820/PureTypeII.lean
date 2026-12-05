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

/-!
# Pure Type II Two-Step Solvable Hermitian Lie Algebras

Proves Chern flatness for finite-dimensional two-step solvable Hermitian Lie algebras of pure
type II (`V = 0`, equivalently `J𝔤' = 𝔤'`) having constant Chern holomorphic sectional curvature,
without unimodularity or nontriviality assumptions (`pureTypeII_constChernHSC_flat`), and
deduces `c = 0` when the Lie algebra is nontrivial (`pureTypeII_constChernHSC_eq_zero`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_34820.pureTypeII_constChernHSC_flat`: any two-step solvable Hermitian
  Lie algebra of pure type II with constant Chern holomorphic sectional curvature is Chern flat
  and has constant Chern holomorphic sectional curvature `0`.
- `Papers.arxiv_2610_34820.pureTypeII_constChernHSC_eq_zero`: when `L` is nontrivial, a
  constant Chern holomorphic sectional curvature `c` must vanish and `lieChernCurvature h = 0`.

## Source correspondence

- Section 1 & Section 5 of `arXiv:2610.34820`: Lie-algebraic pure type II (`V = 0`, `J𝔤' = 𝔤'`)
  Chern flatness under constant Chern holomorphic sectional curvature
  (`pureTypeII_constChernHSC_flat`, `pureTypeII_constChernHSC_eq_zero`).
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2610_34820

section Helpers

private lemma sesq_eq_zero_of_diag_eq_zero {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Q : E → E → ℂ)
    (hadd₁ : ∀ x y z, Q (x + y) z = Q x z + Q y z)
    (hsmul₁ : ∀ c x y, Q (c • x) y = c * Q x y)
    (hadd₂ : ∀ x y z, Q x (y + z) = Q x y + Q x z)
    (hsmul₂ : ∀ c x y, Q x (c • y) = star c * Q x y)
    (hdiag : ∀ x, Q x x = 0) (x y : E) : Q x y = 0 := by
  have h1 := hdiag (x + y)
  have h2 := hdiag (x - y)
  have h3 := hdiag (x + Complex.I • y)
  have h4 := hdiag (x - Complex.I • y)
  have hsub : ∀ a b, Q (a - b) (a - b) = Q a a - Q a b - Q b a + Q b b := fun a b ↦ by
    have hneg : ∀ u v, Q (-u) v = -Q u v := fun u v ↦ by simpa using hsmul₁ (-1) u v
    have hneg₂ : ∀ u v, Q u (-v) = -Q u v := fun u v ↦ by simpa using hsmul₂ (-1) u v
    rw [sub_eq_add_neg, hadd₁, hadd₂, hadd₂, hneg, hneg₂, hneg₂, hneg]
    ring
  rw [hadd₁, hadd₂, hadd₂, hdiag x, hdiag y, zero_add, add_zero] at h1
  rw [hsub x y, hdiag x, hdiag y] at h2
  rw [hadd₁, hadd₂, hadd₂, hsmul₁, hsmul₂, hsmul₁, hsmul₂, hdiag x, hdiag y] at h3
  rw [hsub x (Complex.I • y), hsmul₁, hsmul₂, hsmul₁, hsmul₂, hdiag x, hdiag y] at h4
  have hI : star Complex.I = -Complex.I := by simp
  rw [hI] at h3 h4
  have hsum : (4 : ℂ) * Q x y = 0 := by
    linear_combination h1 - h2 + Complex.I * (h3 - h4) + 2 * (Q x y - Q y x) * Complex.I_sq
  exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)

private lemma chernCurv4_zero_one {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (h : IsHermitianLieAlgebra J g) (W U V : oneZeroSpace h.isComplex) :
    chernCurv4 h 0 W U V = 0 := by
  rw [← zero_smul ℂ (0 : oneZeroSpace h.isComplex), chernCurv4_smul_one, zero_mul]

private lemma chernCurv4_zero_two {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (h : IsHermitianLieAlgebra J g) (Z U V : oneZeroSpace h.isComplex) :
    chernCurv4 h Z 0 U V = 0 := by
  rw [← zero_smul ℂ (0 : oneZeroSpace h.isComplex), chernCurv4_smul_two, star_zero, zero_mul]

private lemma chernCurv4_zero_three {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (h : IsHermitianLieAlgebra J g) (Z W V : oneZeroSpace h.isComplex) :
    chernCurv4 h Z W 0 V = 0 := by
  rw [← zero_smul ℂ (0 : oneZeroSpace h.isComplex), chernCurv4_smul_three, zero_mul]

private lemma chernCurv4_zero_four {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (h : IsHermitianLieAlgebra J g) (Z W U : oneZeroSpace h.isComplex) :
    chernCurv4 h Z W U 0 = 0 := by
  rw [← zero_smul ℂ (0 : oneZeroSpace h.isComplex), chernCurv4_smul_four, star_zero, zero_mul]

private lemma chernCurv4_sum_one {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (h : IsHermitianLieAlgebra J g) {κ : Type*} (s : Finset κ)
    (Z : κ → oneZeroSpace h.isComplex) (W U V : oneZeroSpace h.isComplex) :
    chernCurv4 h (∑ i ∈ s, Z i) W U V = ∑ i ∈ s, chernCurv4 h (Z i) W U V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chernCurv4_zero_one]
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma chernCurv4_sum_two {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (h : IsHermitianLieAlgebra J g) {κ : Type*} (s : Finset κ)
    (Z : oneZeroSpace h.isComplex) (W : κ → oneZeroSpace h.isComplex)
    (U V : oneZeroSpace h.isComplex) :
    chernCurv4 h Z (∑ i ∈ s, W i) U V = ∑ i ∈ s, chernCurv4 h Z (W i) U V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chernCurv4_zero_two]
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma chernCurv4_sum_three {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (h : IsHermitianLieAlgebra J g) {κ : Type*} (s : Finset κ)
    (Z W : oneZeroSpace h.isComplex) (U : κ → oneZeroSpace h.isComplex)
    (V : oneZeroSpace h.isComplex) :
    chernCurv4 h Z W (∑ i ∈ s, U i) V = ∑ i ∈ s, chernCurv4 h Z W (U i) V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chernCurv4_zero_three]
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma chernCurv4_sum_four {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (h : IsHermitianLieAlgebra J g) {κ : Type*} (s : Finset κ)
    (Z W U : oneZeroSpace h.isComplex) (V : κ → oneZeroSpace h.isComplex) :
    chernCurv4 h Z W U (∑ i ∈ s, V i) = ∑ i ∈ s, chernCurv4 h Z W U (V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chernCurv4_zero_four]
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma flat_of_abelian {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (h : IsHermitianLieAlgebra J g) (hab : ∀ x y : L, ⁅x, y⁆ = 0) :
    lieChernCurvature h = 0 ∧ HasConstChernHSC h 0 := by
  have hconn : ∀ x y : L, lieChernConnection h x y = 0 := fun x y ↦
    h.separatingLeft _ fun u ↦ by
      rw [inner_lieChernConnection h x y u, hab, hab, hab, hab]
      simp
  have hconn' : ∀ x : L, lieChernConnection h x = 0 := fun x ↦ LinearMap.ext (hconn x)
  have hR : lieChernCurvature h = 0 := by
    funext x y
    ext u
    change (lieChernConnection h x ∘ₗ lieChernConnection h y -
        lieChernConnection h y ∘ₗ lieChernConnection h x -
        lieChernConnection h ⁅x, y⁆) u = 0
    simp [hconn', hab]
  have h4 : ∀ Z W U V : oneZeroSpace h.isComplex, chernCurv4 h Z W U V = 0 :=
    (lieChernCurvature_eq_zero_iff_chernCurv4_eq_zero h).mp hR
  refine ⟨hR, fun Z _ ↦ ?_⟩
  rw [chernHSC_def, h4 Z Z Z Z, Complex.zero_re, zero_div]

private lemma mul_star_eq_normSq (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj]

private lemma sum4_sum_comm {α β : Type*} [Fintype α] [Fintype β]
    (f : α → α → α → α → β → ℂ) :
    (∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, ∑ s : β, f a b c d s) =
      ∑ s : β, ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, f a b c d s := by
  calc (∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, ∑ s : β, f a b c d s)
      = ∑ a : α, ∑ b : α, ∑ c : α, ∑ s : β, ∑ d : α, f a b c d s := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
    _ = ∑ a : α, ∑ b : α, ∑ s : β, ∑ c : α, ∑ d : α, f a b c d s := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
    _ = ∑ a : α, ∑ s : β, ∑ b : α, ∑ c : α, ∑ d : α, f a b c d s := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ s : β, ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, f a b c d s := Finset.sum_comm

end Helpers

section PureTypeIIMain

/-- A finite-dimensional two-step solvable Hermitian Lie algebra of pure type II (`V = 0`,
equivalently `J𝔤' = 𝔤'`) with constant Chern holomorphic sectional curvature is Chern flat and
has constant Chern holomorphic sectional curvature `0`. -/
theorem pureTypeII_constChernHSC_flat {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hII : IsPureTypeII L J g) (hc : HasConstantChernHSC h) :
    lieChernCurvature h = 0 ∧ HasConstChernHSC h 0 := by
  classical
  obtain ⟨F⟩ := exists_admissibleFrame h
  have hV : fsV J g = ⊥ := (isPureTypeII_def J g).mp hII
  have hq0 : F.q = 0 := F.q_eq_zero_iff.mpr hV
  have hq_empty : IsEmpty (Fin F.q) := by rw [hq0]; exact Fin.isEmpty
  have hsum_V : ∀ f : Fin F.q → ℂ, ∑ α : Fin F.q, f α = 0 :=
    fun f ↦ Finset.sum_eq_zero fun α _ ↦ hq_empty.elim α
  by_cases hr0 : F.r = 0
  · have hH : fsH J = ⊥ := F.r_eq_zero_iff.mp hr0
    have hD : fsDeriv L = ⊥ := by rw [fsDeriv_eq_fsH_sup_fsV h, hH, hV, sup_bot_eq]
    refine flat_of_abelian h fun x y ↦ ?_
    have hmem : ⁅x, y⁆ ∈ (⊥ : Submodule ℝ L) := by rw [← hD]; exact lie_mem_fsDeriv x y
    rwa [Submodule.mem_bot] at hmem
  by_cases hm0 : F.m = 0
  · have hW : fsW J g = ⊥ := F.m_eq_zero_iff.mp hm0
    have htop := fsH_sup_fsV_sup_J_sup_fsW_eq_top h
    rw [hV, hW, Submodule.map_bot, sup_bot_eq, sup_bot_eq, sup_bot_eq] at htop
    have hD : fsDeriv L = ⊤ := eq_top_iff.mpr (htop.symm ▸ fsH_le_fsDeriv)
    refine flat_of_abelian h fun x y ↦ ?_
    exact fsDeriv_bracket_eq_zero htwo (hD ▸ Submodule.mem_top) (hD ▸ Submodule.mem_top)
  have hr_pos : 0 < F.r := Nat.pos_of_ne_zero hr0
  have hm_pos : 0 < F.m := Nat.pos_of_ne_zero hm0
  let i₀ : Fin F.r := ⟨0, hr_pos⟩
  let a₀ : Fin F.m := ⟨0, hm_pos⟩
  have hu : metricMat h F.basis = 1 := by
    ext p q
    rw [Matrix.one_apply]
    rcases p with i | (α | a) <;> rcases q with j | (β | b)
    · rw [metricMat_fsIdxH_fsIdxH F i j]; simp
    · exact hq_empty.elim β
    · rw [metricMat_fsIdxH_fsIdxW F i b]; simp
    · exact hq_empty.elim α
    · exact hq_empty.elim α
    · exact hq_empty.elim α
    · rw [metricMat_fsIdxW_fsIdxH F a j]; simp
    · exact hq_empty.elim β
    · rw [metricMat_fsIdxW_fsIdxW F a b]; simp
  have hnormSq : ∀ p : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
      normSqOneZero h.isComplex g (F.basis p) = 1 := fun p ↦ by
    rw [← Complex.ofReal_inj, coe_normSqOneZero_eq_hermitianMetric h.isSymm,
      ← metricMat_apply h F.basis p p, hu, Matrix.one_apply_eq]
    rfl
  obtain ⟨c, hconst⟩ := hc
  have hdiag : ∀ p : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
      (chernCurv4 h (F.basis p) (F.basis p) (F.basis p) (F.basis p)).re = c := fun p ↦ by
    have hhc := hconst (F.basis p) (F.basis.ne_zero p)
    rw [chernHSC_def, hnormSq p, one_pow, div_one] at hhc
    exact hhc
  have hc_nonneg : 0 ≤ c := by
    have hR := chernCurv4_unitary h F.basis hu (fsIdxH i₀) (fsIdxH i₀) (fsIdxH i₀) (fsIdxH i₀)
    have hsum : chernCurv4 h (F.basis (fsIdxH i₀)) (F.basis (fsIdxH i₀))
          (F.basis (fsIdxH i₀)) (F.basis (fsIdxH i₀)) =
        ∑ a : Fin F.m,
          (Complex.normSq (structD h F.basis (fsIdxH i₀) (fsIdxH i₀) (fsIdxW a)) : ℂ) := by
      rw [hR, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [structD_fsIdxH F htwo, zero_mul, star_zero, mul_zero, sub_zero,
        Finset.sum_const_zero, zero_add]
      rw [hsum_V, zero_add]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [mul_star_eq_normSq]
    have hre := congrArg Complex.re hsum
    rw [hdiag (fsIdxH i₀), Complex.re_sum] at hre
    rw [hre]
    exact Finset.sum_nonneg fun a _ ↦ by simpa using Complex.normSq_nonneg _
  have hc_nonpos : c ≤ 0 := by
    have hR := chernCurv4_unitary h F.basis hu (fsIdxW a₀) (fsIdxW a₀) (fsIdxW a₀) (fsIdxW a₀)
    have hsum : chernCurv4 h (F.basis (fsIdxW a₀)) (F.basis (fsIdxW a₀))
          (F.basis (fsIdxW a₀)) (F.basis (fsIdxW a₀)) =
        -∑ s : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
          (Complex.normSq (structD h F.basis s (fsIdxW a₀) (fsIdxW a₀)) : ℂ) := by
      rw [hR, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [structD_fsIdxW F a₀, mul_zero, star_zero, sub_zero, zero_sub,
        mul_star_eq_normSq]
    have hre := congrArg Complex.re hsum
    rw [hdiag (fsIdxW a₀), Complex.neg_re, Complex.re_sum] at hre
    rw [hre]
    exact neg_nonpos.mpr (Finset.sum_nonneg fun s _ ↦ by simpa using Complex.normSq_nonneg _)
  have hc0 : c = 0 := le_antisymm hc_nonpos hc_nonneg
  have hconst0 : HasConstChernHSC h 0 := hc0 ▸ hconst
  have hsymm0 : ∀ Z W U V : oneZeroSpace h.isComplex, symmChernCurv4 h Z W U V = 0 := by
    have hpol := (hasConstChernHSC_iff_symmChernCurv4 h 0).mp hconst0
    intro Z W U V
    simpa using hpol Z W U V
  -- Step A: `D_{s, W a}^{W b} = 0` for all `s` and `a, b : Fin F.m`.
  have hQ_W : ∀ (s : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) (z : Fin F.m → ℂ),
      ∑ a : Fin F.m, ∑ b : Fin F.m, z a * star (z b) *
        structD h F.basis s (fsIdxW a) (fsIdxW b) = 0 := by
    intro s z
    have hZ0 : chernCurv4 h (∑ a : Fin F.m, z a • F.basis (fsIdxW a))
        (∑ b : Fin F.m, z b • F.basis (fsIdxW b))
        (∑ c' : Fin F.m, z c' • F.basis (fsIdxW c'))
        (∑ d : Fin F.m, z d • F.basis (fsIdxW d)) = 0 := by
      rw [← symmChernCurv4_diag h]
      exact hsymm0 _ _ _ _
    let f : (Fin F.r ⊕ Fin F.q ⊕ Fin F.m) → Fin F.m → Fin F.m → ℂ :=
      fun s' a d ↦ z a * star (z d) * structD h F.basis s' (fsIdxW a) (fsIdxW d)
    have hexp1 : chernCurv4 h (∑ a : Fin F.m, z a • F.basis (fsIdxW a))
          (∑ b : Fin F.m, z b • F.basis (fsIdxW b))
          (∑ c' : Fin F.m, z c' • F.basis (fsIdxW c'))
          (∑ d : Fin F.m, z d • F.basis (fsIdxW d)) =
        -∑ s' : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
          ∑ a : Fin F.m, ∑ b : Fin F.m, ∑ c' : Fin F.m, ∑ d : Fin F.m,
            f s' a d * star (f s' b c') := by
      have h4sum : chernCurv4 h (∑ a : Fin F.m, z a • F.basis (fsIdxW a))
            (∑ b : Fin F.m, z b • F.basis (fsIdxW b))
            (∑ c' : Fin F.m, z c' • F.basis (fsIdxW c'))
            (∑ d : Fin F.m, z d • F.basis (fsIdxW d)) =
          ∑ a : Fin F.m, ∑ b : Fin F.m, ∑ c' : Fin F.m, ∑ d : Fin F.m,
            -∑ s' : Fin F.r ⊕ Fin F.q ⊕ Fin F.m, f s' a d * star (f s' b c') := by
        rw [chernCurv4_sum_one]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [chernCurv4_smul_one, chernCurv4_sum_two, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [chernCurv4_smul_two, chernCurv4_sum_three, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c' _ ↦ ?_
        rw [chernCurv4_smul_three, chernCurv4_sum_four, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [chernCurv4_smul_four, chernCurv4_unitary h F.basis hu]
        have hunit : (∑ s' : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
            (structD h F.basis (fsIdxW c') (fsIdxW a) s' *
              star (structD h F.basis (fsIdxW d) (fsIdxW b) s') -
            structD h F.basis s' (fsIdxW a) (fsIdxW d) *
              star (structD h F.basis s' (fsIdxW b) (fsIdxW c')) -
            structD h F.basis s' (fsIdxW a) (fsIdxW b) *
              star (structD h F.basis (fsIdxW d) s' (fsIdxW c')) -
            star (structD h F.basis s' (fsIdxW b) (fsIdxW a)) *
              structD h F.basis (fsIdxW c') s' (fsIdxW d))) =
            -∑ s' : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
              structD h F.basis s' (fsIdxW a) (fsIdxW d) *
                star (structD h F.basis s' (fsIdxW b) (fsIdxW c')) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          simp only [structD_fsIdxW F c', structD_fsIdxW F d, mul_zero, star_zero,
            sub_zero, zero_sub]
        rw [hunit]
        simp_rw [mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        dsimp only [f]
        rw [star_mul', star_mul', star_star]
        ring
      rw [h4sum]
      simp_rw [Finset.sum_neg_distrib]
      rw [sum4_sum_comm]
    have hnorm : ∀ s' : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
        (∑ a : Fin F.m, ∑ b : Fin F.m, ∑ c' : Fin F.m, ∑ d : Fin F.m,
          f s' a d * star (f s' b c')) =
          (Complex.normSq (∑ a : Fin F.m, ∑ d : Fin F.m, f s' a d) : ℂ) := fun s' ↦ by
      rw [← mul_star_eq_normSq, star_sum]
      simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      symm
      calc (∑ d : Fin F.m, ∑ b : Fin F.m, ∑ c' : Fin F.m, f s' a d * star (f s' b c'))
          = ∑ b : Fin F.m, ∑ d : Fin F.m, ∑ c' : Fin F.m, f s' a d * star (f s' b c') :=
              Finset.sum_comm
        _ = ∑ b : Fin F.m, ∑ c' : Fin F.m, ∑ d : Fin F.m, f s' a d * star (f s' b c') :=
              Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
    simp_rw [hnorm] at hexp1
    rw [hexp1] at hZ0
    have hre := congrArg Complex.re hZ0
    simp only [Complex.neg_re, Complex.re_sum, Complex.ofReal_re, Complex.zero_re,
      neg_eq_zero] at hre
    have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦
      Complex.normSq_nonneg _).mp hre s (Finset.mem_univ s)
    exact Complex.normSq_eq_zero.mp hs0
  have hD_WW : ∀ (s : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) (a b : Fin F.m),
      structD h F.basis s (fsIdxW a) (fsIdxW b) = 0 := by
    intro s a b
    let Q : (Fin F.m → ℂ) → (Fin F.m → ℂ) → ℂ := fun z w ↦
      ∑ c' : Fin F.m, ∑ d : Fin F.m, z c' * star (w d) *
        structD h F.basis s (fsIdxW c') (fsIdxW d)
    have hQ0 : ∀ z w : Fin F.m → ℂ, Q z w = 0 := sesq_eq_zero_of_diag_eq_zero Q
      (fun x y z ↦ by
        simp only [Q, Pi.add_apply, add_mul, Finset.sum_add_distrib])
      (fun k x y ↦ by
        simp only [Q, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring)
      (fun x y z ↦ by
        simp only [Q, Pi.add_apply, star_add, mul_add, add_mul, Finset.sum_add_distrib])
      (fun k x y ↦ by
        simp only [Q, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
        refine Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring)
      (fun z ↦ hQ_W s z)
    have hspec := hQ0 (fun c' ↦ if c' = a then 1 else 0) (fun d ↦ if d = b then 1 else 0)
    simpa [Q] using hspec
  -- Step B: `D_{H k, H i}^{W a} = -D_{H i, H k}^{W a}` for all `i, k : Fin F.r`, `a : Fin F.m`.
  have hS_H : ∀ (a : Fin F.m) (u : Fin F.r → ℂ),
      ∑ i : Fin F.r, ∑ k : Fin F.r, u i * u k *
        structD h F.basis (fsIdxH k) (fsIdxH i) (fsIdxW a) = 0 := by
    intro a u
    have hU0 : chernCurv4 h (∑ i : Fin F.r, u i • F.basis (fsIdxH i))
        (∑ j : Fin F.r, u j • F.basis (fsIdxH j))
        (∑ k : Fin F.r, u k • F.basis (fsIdxH k))
        (∑ l : Fin F.r, u l • F.basis (fsIdxH l)) = 0 := by
      rw [← symmChernCurv4_diag h]
      exact hsymm0 _ _ _ _
    let gH : Fin F.m → Fin F.r → Fin F.r → ℂ :=
      fun b i k ↦ u i * u k * structD h F.basis (fsIdxH k) (fsIdxH i) (fsIdxW b)
    have hexp1 : chernCurv4 h (∑ i : Fin F.r, u i • F.basis (fsIdxH i))
          (∑ j : Fin F.r, u j • F.basis (fsIdxH j))
          (∑ k : Fin F.r, u k • F.basis (fsIdxH k))
          (∑ l : Fin F.r, u l • F.basis (fsIdxH l)) =
        ∑ b : Fin F.m, ∑ i : Fin F.r, ∑ j : Fin F.r, ∑ k : Fin F.r, ∑ l : Fin F.r,
          gH b i k * star (gH b j l) := by
      have h4sum : chernCurv4 h (∑ i : Fin F.r, u i • F.basis (fsIdxH i))
            (∑ j : Fin F.r, u j • F.basis (fsIdxH j))
            (∑ k : Fin F.r, u k • F.basis (fsIdxH k))
            (∑ l : Fin F.r, u l • F.basis (fsIdxH l)) =
          ∑ i : Fin F.r, ∑ j : Fin F.r, ∑ k : Fin F.r, ∑ l : Fin F.r,
            ∑ b : Fin F.m, gH b i k * star (gH b j l) := by
        rw [chernCurv4_sum_one]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [chernCurv4_smul_one, chernCurv4_sum_two, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [chernCurv4_smul_two, chernCurv4_sum_three, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [chernCurv4_smul_three, chernCurv4_sum_four, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [chernCurv4_smul_four, chernCurv4_unitary h F.basis hu]
        have hunit : (∑ s : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
            (structD h F.basis (fsIdxH k) (fsIdxH i) s *
              star (structD h F.basis (fsIdxH l) (fsIdxH j) s) -
            structD h F.basis s (fsIdxH i) (fsIdxH l) *
              star (structD h F.basis s (fsIdxH j) (fsIdxH k)) -
            structD h F.basis s (fsIdxH i) (fsIdxH j) *
              star (structD h F.basis (fsIdxH l) s (fsIdxH k)) -
            star (structD h F.basis s (fsIdxH j) (fsIdxH i)) *
              structD h F.basis (fsIdxH k) s (fsIdxH l))) =
            ∑ b : Fin F.m,
              structD h F.basis (fsIdxH k) (fsIdxH i) (fsIdxW b) *
                star (structD h F.basis (fsIdxH l) (fsIdxH j) (fsIdxW b)) := by
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          simp only [structD_fsIdxH F htwo, zero_mul, star_zero, mul_zero, sub_zero,
            Finset.sum_const_zero, zero_add]
          rw [hsum_V, zero_add]
        rw [hunit, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        dsimp only [gH]
        rw [star_mul', star_mul']
        ring
      rw [h4sum, sum4_sum_comm]
    have hnorm : ∀ b : Fin F.m,
        (∑ i : Fin F.r, ∑ j : Fin F.r, ∑ k : Fin F.r, ∑ l : Fin F.r,
          gH b i k * star (gH b j l)) =
          (Complex.normSq (∑ i : Fin F.r, ∑ k : Fin F.r, gH b i k) : ℂ) := fun b ↦ by
      rw [← mul_star_eq_normSq, star_sum]
      simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    simp_rw [hnorm] at hexp1
    rw [hexp1] at hU0
    have hre := congrArg Complex.re hU0
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hre
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      Complex.normSq_nonneg _).mp hre a (Finset.mem_univ a)
    exact Complex.normSq_eq_zero.mp ha0
  have hD_HHW_skew : ∀ (a : Fin F.m) (i k : Fin F.r),
      structD h F.basis (fsIdxH k) (fsIdxH i) (fsIdxW a) =
        -structD h F.basis (fsIdxH i) (fsIdxH k) (fsIdxW a) := by
    intro a i k
    let v : Fin F.r → ℂ := fun t ↦ if t = i then 1 else 0
    let w : Fin F.r → ℂ := fun t ↦ if t = k then 1 else 0
    have hv := hS_H a v
    have hw := hS_H a w
    have hvw := hS_H a (v + w)
    have hsum_vw : (∑ p : Fin F.r, ∑ q : Fin F.r, (v + w) p * (v + w) q *
          structD h F.basis (fsIdxH q) (fsIdxH p) (fsIdxW a)) =
        (∑ p : Fin F.r, ∑ q : Fin F.r, v p * v q *
          structD h F.basis (fsIdxH q) (fsIdxH p) (fsIdxW a)) +
        (∑ p : Fin F.r, ∑ q : Fin F.r, w p * w q *
          structD h F.basis (fsIdxH q) (fsIdxH p) (fsIdxW a)) +
        structD h F.basis (fsIdxH k) (fsIdxH i) (fsIdxW a) +
        structD h F.basis (fsIdxH i) (fsIdxH k) (fsIdxW a) := by
      have hvw_split : (∑ p : Fin F.r, ∑ q : Fin F.r, (v + w) p * (v + w) q *
            structD h F.basis (fsIdxH q) (fsIdxH p) (fsIdxW a)) =
          (∑ p : Fin F.r, ∑ q : Fin F.r, v p * v q *
            structD h F.basis (fsIdxH q) (fsIdxH p) (fsIdxW a)) +
          (∑ p : Fin F.r, ∑ q : Fin F.r, w p * w q *
            structD h F.basis (fsIdxH q) (fsIdxH p) (fsIdxW a)) +
          (∑ p : Fin F.r, ∑ q : Fin F.r, v p * w q *
            structD h F.basis (fsIdxH q) (fsIdxH p) (fsIdxW a)) +
          (∑ p : Fin F.r, ∑ q : Fin F.r, w p * v q *
            structD h F.basis (fsIdxH q) (fsIdxH p) (fsIdxW a)) := by
        simp only [Pi.add_apply]
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hvw_split]
      have h1 : (∑ p : Fin F.r, ∑ q : Fin F.r, v p * w q *
            structD h F.basis (fsIdxH q) (fsIdxH p) (fsIdxW a)) =
          structD h F.basis (fsIdxH k) (fsIdxH i) (fsIdxW a) := by
        simp [v, w]
      have h2 : (∑ p : Fin F.r, ∑ q : Fin F.r, w p * v q *
            structD h F.basis (fsIdxH q) (fsIdxH p) (fsIdxW a)) =
          structD h F.basis (fsIdxH i) (fsIdxH k) (fsIdxW a) := by
        simp [v, w]
      rw [h1, h2]
    rw [hsum_vw, hv, hw, add_zero, zero_add] at hvw
    exact eq_neg_of_add_eq_zero_left hvw
  -- Step C: `D_{H k, H i}^{W a} = 0` for all `i, k : Fin F.r`, `a : Fin F.m`.
  have hD_HHW : ∀ (a : Fin F.m) (i k : Fin F.r),
      structD h F.basis (fsIdxH k) (fsIdxH i) (fsIdxW a) = 0 := by
    intro a i k
    have hsum_a : ∑ i' : Fin F.r, ∑ k' : Fin F.r,
        Complex.normSq (structD h F.basis (fsIdxH k') (fsIdxH i') (fsIdxW a)) = 0 := by
      have hper_i : ∀ i' : Fin F.r,
          (∑ k' : Fin F.r,
              ((Complex.normSq (structD h F.basis (fsIdxH i') (fsIdxW a) (fsIdxH k')) : ℂ) -
                (Complex.normSq (structD h F.basis (fsIdxH k') (fsIdxW a) (fsIdxH i')) : ℂ))) +
            ∑ k' : Fin F.r,
              (Complex.normSq (structD h F.basis (fsIdxH k') (fsIdxH i') (fsIdxW a)) : ℂ) = 0 := by
        intro i'
        have h4 : chernCurv4 h (F.basis (fsIdxW a)) (F.basis (fsIdxW a))
              (F.basis (fsIdxH i')) (F.basis (fsIdxH i')) +
            chernCurv4 h (F.basis (fsIdxH i')) (F.basis (fsIdxW a))
              (F.basis (fsIdxW a)) (F.basis (fsIdxH i')) +
            chernCurv4 h (F.basis (fsIdxW a)) (F.basis (fsIdxH i'))
              (F.basis (fsIdxH i')) (F.basis (fsIdxW a)) +
            chernCurv4 h (F.basis (fsIdxH i')) (F.basis (fsIdxH i'))
              (F.basis (fsIdxW a)) (F.basis (fsIdxW a)) = 0 := by
          have hs := hsymm0 (F.basis (fsIdxW a)) (F.basis (fsIdxW a))
            (F.basis (fsIdxH i')) (F.basis (fsIdxH i'))
          rw [symmChernCurv4_def] at hs
          simpa using congrArg ((4 : ℂ) * ·) hs
        have hT1 : chernCurv4 h (F.basis (fsIdxW a)) (F.basis (fsIdxW a))
              (F.basis (fsIdxH i')) (F.basis (fsIdxH i')) =
            ∑ k' : Fin F.r,
              ((Complex.normSq (structD h F.basis (fsIdxH i') (fsIdxW a) (fsIdxH k')) : ℂ) -
                (Complex.normSq (structD h F.basis (fsIdxH k') (fsIdxW a) (fsIdxH i')) : ℂ)) := by
          rw [chernCurv4_unitary h F.basis hu, Fintype.sum_sum_type, Fintype.sum_sum_type]
          have hW0 : ∑ b : Fin F.m, (structD h F.basis (fsIdxH i') (fsIdxW a) (fsIdxW b) *
                star (structD h F.basis (fsIdxH i') (fsIdxW a) (fsIdxW b)) -
              structD h F.basis (fsIdxW b) (fsIdxW a) (fsIdxH i') *
                star (structD h F.basis (fsIdxW b) (fsIdxW a) (fsIdxH i')) -
              structD h F.basis (fsIdxW b) (fsIdxW a) (fsIdxW a) *
                star (structD h F.basis (fsIdxH i') (fsIdxW b) (fsIdxH i')) -
              star (structD h F.basis (fsIdxW b) (fsIdxW a) (fsIdxW a)) *
                structD h F.basis (fsIdxH i') (fsIdxW b) (fsIdxH i')) = 0 :=
            Finset.sum_eq_zero fun b _ ↦ by
              simp [hD_WW, structD_fsIdxW F b]
          rw [hsum_V, hW0, add_zero, add_zero]
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          simp only [hD_WW (fsIdxH k') a a, star_zero, zero_mul, sub_zero, mul_star_eq_normSq]
        have hT2 : chernCurv4 h (F.basis (fsIdxH i')) (F.basis (fsIdxW a))
              (F.basis (fsIdxW a)) (F.basis (fsIdxH i')) =
            ∑ k' : Fin F.r,
              (Complex.normSq (structD h F.basis (fsIdxH k') (fsIdxH i') (fsIdxW a)) : ℂ) := by
          rw [chernCurv4_unitary h F.basis hu, Fintype.sum_sum_type, Fintype.sum_sum_type]
          rw [hsum_V, zero_add]
          have hW0 : ∑ b : Fin F.m,
              (structD h F.basis (fsIdxW a) (fsIdxH i') (fsIdxW b) *
                star (structD h F.basis (fsIdxH i') (fsIdxW a) (fsIdxW b)) -
              structD h F.basis (fsIdxW b) (fsIdxH i') (fsIdxH i') *
                star (structD h F.basis (fsIdxW b) (fsIdxW a) (fsIdxW a)) -
              structD h F.basis (fsIdxW b) (fsIdxH i') (fsIdxW a) *
                star (structD h F.basis (fsIdxH i') (fsIdxW b) (fsIdxW a)) -
              star (structD h F.basis (fsIdxW b) (fsIdxW a) (fsIdxH i')) *
                structD h F.basis (fsIdxW a) (fsIdxW b) (fsIdxH i')) = 0 :=
            Finset.sum_eq_zero fun b _ ↦ by
              simp [structD_fsIdxW F a, structD_fsIdxW F b]
          rw [hW0, add_zero]
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          simp only [structD_fsIdxW F a, structD_fsIdxH F htwo, zero_mul, mul_zero, sub_zero,
            zero_sub, hD_HHW_skew a k' i', star_neg, mul_neg, neg_neg, mul_star_eq_normSq]
        have hT3 : chernCurv4 h (F.basis (fsIdxW a)) (F.basis (fsIdxH i'))
              (F.basis (fsIdxH i')) (F.basis (fsIdxW a)) =
            ∑ k' : Fin F.r,
              (Complex.normSq (structD h F.basis (fsIdxH k') (fsIdxH i') (fsIdxW a)) : ℂ) := by
          rw [chernCurv4_conj_symm h, hT2, star_sum]
          refine Finset.sum_congr rfl fun k' _ ↦ Complex.conj_ofReal _
        have hT4 : chernCurv4 h (F.basis (fsIdxH i')) (F.basis (fsIdxH i'))
              (F.basis (fsIdxW a)) (F.basis (fsIdxW a)) =
            -∑ k' : Fin F.r,
              (Complex.normSq (structD h F.basis (fsIdxH k') (fsIdxH i') (fsIdxW a)) : ℂ) := by
          rw [chernCurv4_unitary h F.basis hu, Fintype.sum_sum_type, Fintype.sum_sum_type]
          rw [hsum_V, zero_add]
          have hW0 : ∑ b : Fin F.m,
              (structD h F.basis (fsIdxW a) (fsIdxH i') (fsIdxW b) *
                star (structD h F.basis (fsIdxW a) (fsIdxH i') (fsIdxW b)) -
              structD h F.basis (fsIdxW b) (fsIdxH i') (fsIdxW a) *
                star (structD h F.basis (fsIdxW b) (fsIdxH i') (fsIdxW a)) -
              structD h F.basis (fsIdxW b) (fsIdxH i') (fsIdxH i') *
                star (structD h F.basis (fsIdxW a) (fsIdxW b) (fsIdxW a)) -
              star (structD h F.basis (fsIdxW b) (fsIdxH i') (fsIdxH i')) *
                structD h F.basis (fsIdxW a) (fsIdxW b) (fsIdxW a)) = 0 :=
            Finset.sum_eq_zero fun b _ ↦ by
              simp [structD_fsIdxW F a, structD_fsIdxW F b]
          rw [hW0, add_zero, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          simp only [structD_fsIdxW F a, structD_fsIdxH F htwo, zero_mul, mul_zero, sub_zero,
            zero_sub, mul_star_eq_normSq]
        rw [hT1, hT2, hT3, hT4] at h4
        linear_combination h4
      have htot : (∑ i' : Fin F.r, ∑ k' : Fin F.r,
            ((Complex.normSq (structD h F.basis (fsIdxH i') (fsIdxW a) (fsIdxH k')) : ℂ) -
              (Complex.normSq (structD h F.basis (fsIdxH k') (fsIdxW a) (fsIdxH i')) : ℂ))) +
          ∑ i' : Fin F.r, ∑ k' : Fin F.r,
            (Complex.normSq (structD h F.basis (fsIdxH k') (fsIdxH i') (fsIdxW a)) : ℂ) = 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun i' _ ↦ hper_i i'
      have hcancel : (∑ i' : Fin F.r, ∑ k' : Fin F.r,
          ((Complex.normSq (structD h F.basis (fsIdxH i') (fsIdxW a) (fsIdxH k')) : ℂ) -
            (Complex.normSq (structD h F.basis (fsIdxH k') (fsIdxW a) (fsIdxH i')) : ℂ))) = 0 := by
        simp_rw [Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
        exact sub_self _
      rw [hcancel, zero_add] at htot
      have hre := congrArg Complex.re htot
      simpa only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] using hre
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
      Finset.sum_nonneg fun k' _ ↦ Complex.normSq_nonneg _).mp hsum_a i (Finset.mem_univ i)
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
      Complex.normSq_nonneg _).mp hi0 k (Finset.mem_univ k)
    exact Complex.normSq_eq_zero.mp hk0
  -- Step D: Full curvature vanishes.
  have hD_top_W : ∀ x y : Fin F.r ⊕ Fin F.q ⊕ Fin F.m, ∀ a : Fin F.m,
      structD h F.basis x y (fsIdxW a) = 0 := by
    intro x y a
    rcases x with i | (α | b) <;> rcases y with j | (β | c')
    · exact hD_HHW a j i
    · exact hq_empty.elim β
    · exact hD_WW (fsIdxH i) c' a
    · exact hq_empty.elim α
    · exact hq_empty.elim α
    · exact hq_empty.elim α
    · exact structD_fsIdxW F b (fsIdxH j) (fsIdxW a)
    · exact hq_empty.elim β
    · exact structD_fsIdxW F b (fsIdxW c') (fsIdxW a)
  have hD_mid_H : ∀ (x : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) (j : Fin F.r)
      (z : Fin F.r ⊕ Fin F.q ⊕ Fin F.m),
      structD h F.basis x (fsIdxH j) z = 0 := by
    intro x j z
    rcases z with k | (α | a)
    · exact structD_fsIdxH F htwo x k j
    · exact hq_empty.elim α
    · exact hD_top_W x (fsIdxH j) a
  have hR_not_WWHH : ∀ p q u v : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
      ¬ (∃ a b : Fin F.m, ∃ i j : Fin F.r,
          p = fsIdxW a ∧ q = fsIdxW b ∧ u = fsIdxH i ∧ v = fsIdxH j) →
      chernCurv4 h (F.basis p) (F.basis q) (F.basis u) (F.basis v) = 0 := by
    intro p q u v hnot
    rw [chernCurv4_unitary h F.basis hu]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hterm3 : structD h F.basis s p q * star (structD h F.basis v s u) = 0 := by
      rcases s with k | (α | c')
      · rw [hD_mid_H v k u, star_zero, mul_zero]
      · exact hq_empty.elim α
      · rw [structD_fsIdxW F c' p q, zero_mul]
    have hterm4 : star (structD h F.basis s q p) * structD h F.basis u s v = 0 := by
      rcases s with k | (α | c')
      · rw [hD_mid_H u k v, mul_zero]
      · exact hq_empty.elim α
      · rw [structD_fsIdxW F c' q p, star_zero, zero_mul]
    rw [hterm3, hterm4, sub_zero, sub_zero]
    rcases p with pH | (α | a)
    · simp [hD_mid_H]
    · exact hq_empty.elim α
    · rcases q with qH | (β | b)
      · simp [hD_mid_H]
      · exact hq_empty.elim β
      · rcases u with i | (γ | c')
        · rcases v with j | (δ | d)
          · exact False.elim (hnot ⟨a, b, i, j, rfl, rfl, rfl, rfl⟩)
          · exact hq_empty.elim δ
          · simp [structD_fsIdxW F d, hD_top_W]
        · exact hq_empty.elim γ
        · simp [structD_fsIdxW F c', hD_top_W]
  have hR_basis : ∀ p q u v : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
      chernCurv4 h (F.basis p) (F.basis q) (F.basis u) (F.basis v) = 0 := by
    intro p q u v
    by_cases hwwhh : ∃ a b : Fin F.m, ∃ i j : Fin F.r,
        p = fsIdxW a ∧ q = fsIdxW b ∧ u = fsIdxH i ∧ v = fsIdxH j
    · rcases hwwhh with ⟨a, b, i, j, rfl, rfl, rfl, rfl⟩
      have hs := hsymm0 (F.basis (fsIdxW a)) (F.basis (fsIdxW b))
        (F.basis (fsIdxH i)) (F.basis (fsIdxH j))
      rw [symmChernCurv4_def] at hs
      have h4 := congrArg ((4 : ℂ) * ·) hs
      simp only [mul_zero, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (4 : ℂ) ≠ 0),
        one_mul] at h4
      have h2 : chernCurv4 h (F.basis (fsIdxH i)) (F.basis (fsIdxW b))
          (F.basis (fsIdxW a)) (F.basis (fsIdxH j)) = 0 :=
        hR_not_WWHH _ _ _ _ fun ⟨a', _, _, _, hpa, _⟩ ↦ by simp [fsIdxH_def, fsIdxW_def] at hpa
      have h3 : chernCurv4 h (F.basis (fsIdxW a)) (F.basis (fsIdxH j))
          (F.basis (fsIdxH i)) (F.basis (fsIdxW b)) = 0 :=
        hR_not_WWHH _ _ _ _ fun ⟨_, b', _, _, _, hqb, _⟩ ↦ by simp [fsIdxH_def, fsIdxW_def] at hqb
      have h5 : chernCurv4 h (F.basis (fsIdxH i)) (F.basis (fsIdxH j))
          (F.basis (fsIdxW a)) (F.basis (fsIdxW b)) = 0 :=
        hR_not_WWHH _ _ _ _ fun ⟨a', _, _, _, hpa, _⟩ ↦ by simp [fsIdxH_def, fsIdxW_def] at hpa
      rw [h2, h3, h5, add_zero, add_zero, add_zero] at h4
      exact h4
    · exact hR_not_WWHH p q u v hwwhh
  have hR_all : ∀ Z W U V : oneZeroSpace h.isComplex, chernCurv4 h Z W U V = 0 := by
    intro Z W U V
    rw [← F.basis.sum_repr Z, ← F.basis.sum_repr W, ← F.basis.sum_repr U,
      ← F.basis.sum_repr V]
    rw [chernCurv4_sum_one]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [chernCurv4_smul_one, chernCurv4_sum_two]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun q _ ↦ ?_)
    rw [chernCurv4_smul_two, chernCurv4_sum_three]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ ↦ ?_)
    rw [chernCurv4_smul_three, chernCurv4_sum_four]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun v _ ↦ ?_)
    rw [chernCurv4_smul_four, hR_basis p q u v, mul_zero]
  have hR : lieChernCurvature h = 0 :=
    (lieChernCurvature_eq_zero_iff_chernCurv4_eq_zero h).mpr hR_all
  refine ⟨hR, fun Z _ ↦ ?_⟩
  rw [chernHSC_def, hR_all Z Z Z Z, Complex.zero_re, zero_div]

/-- If a nontrivial finite-dimensional two-step solvable Hermitian Lie algebra of pure type II
has constant Chern holomorphic sectional curvature `c`, then `c = 0` and its Chern curvature
vanishes identically. -/
theorem pureTypeII_constChernHSC_eq_zero {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] [Nontrivial L] {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hII : IsPureTypeII L J g) {c : ℝ} (hc : HasConstChernHSC h c) :
    c = 0 ∧ lieChernCurvature h = 0 := by
  obtain ⟨hR, h0⟩ := pureTypeII_constChernHSC_flat h htwo hII ⟨c, hc⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  let Z : oneZeroSpace h.isComplex := oneZeroVec h.isComplex x
  have hZ : Z ≠ 0 := fun h0Z ↦
    hx ((oneZeroVec_bijective h.isComplex).1 (h0Z.trans (map_zero _).symm))
  exact ⟨(hc Z hZ).symm.trans (h0 Z hZ), hR⟩

end PureTypeIIMain

end Papers.arxiv_2610_34820
