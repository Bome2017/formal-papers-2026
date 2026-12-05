module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Andrey Mamontov, Sergey Shpectorov, and Victor
Zhelyabin, "Radicals in primitive axial algebras", arXiv:2602.11984 (v1),
https://arxiv.org/abs/2602.11984. Original paper copyright (c) 2026 Andrey Mamontov, Sergey
Shpectorov, Victor Zhelyabin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2602_11984/README.md.
-/
public import Papers.arxiv_2602_11984.QuotientAndExamples
public import Papers.arxiv_2602_11984.RadicalsAndBlocks

/-!
# Ideal Complements and Semisimplicity Under Non-Degenerate Frobenius Forms

Complement decomposition of arbitrary two-sided ideals and semisimple block decomposition of
primitive axial algebras equipped with a non-degenerate Frobenius form ($A^\perp = 0$) over an
arbitrary field:

1. **Magma of axis products and ideal complements**: inductive multiplicative closure `MulClosure`
   spanning `NonUnitalAlgebra.adjoin`, orthogonality of outside-ideal axis products to any ideal,
   cross-annihilation of inside- and outside-ideal axis products and generated subalgebras, bundled
   complementary ideals `idealSubalgebraIn` ($A_1$) and `idealSubalgebraOut` ($A_2$), and equality
   $U = A_1$ with $A = A_1 \oplus A_2$.
2. **Symmetry of axis dominance, semisimplicity, and triviality of the Jacobson radical**:
   equality $I_b = I_a$ whenever $b \in X \cap I_a$, symmetry of `AxisDominates`, pairwise
   annihilation $I_c I_{c'} = 0$ for distinct block classes, simplicity and primitive axial
   structure of each block $(I_c, c)$, internal direct-sum decomposition $A = \bigoplus_{c \in C}
   I_c$, maximality of the complementary block sums $J_c = \bigoplus_{c' \neq c} I_{c'}$, and
   vanishing $J(A) = 0$ of the Jacobson radical.

## Main declarations

- **Multiplicative magma closure**: `Papers.arxiv_2602_11984.MulClosure`,
  `Papers.arxiv_2602_11984.mulClosure_subset_adjoin`,
  `Papers.arxiv_2602_11984.adjoin_toSubmodule_eq_span_mulClosure`.
- **Non-degeneracy & ideal complements**:
  `Papers.arxiv_2602_11984.apply_self_ne_zero_of_frobeniusRadical_eq_bot`,
  `Papers.arxiv_2602_11984.axialRadical_eq_bot_of_frobeniusRadical_eq_bot`,
  `Papers.arxiv_2602_11984.exists_mem_of_ideal_ne_bot_of_frobeniusRadical_eq_bot`,
  `Papers.arxiv_2602_11984.frobenius_eq_zero_of_mem_mulClosure_diff`,
  `Papers.arxiv_2602_11984.mul_eq_zero_of_mem_mulClosure`,
  `Papers.arxiv_2602_11984.mul_eq_zero_of_mem_adjoin_inter_diff`,
  `Papers.arxiv_2602_11984.idealSubalgebraIn`,
  `Papers.arxiv_2602_11984.idealSubalgebraOut`,
  `Papers.arxiv_2602_11984.toNonUnitalSubalgebra_idealSubalgebraIn`,
  `Papers.arxiv_2602_11984.toNonUnitalSubalgebra_idealSubalgebraOut`,
  `Papers.arxiv_2602_11984.isCompl_idealSubalgebraIn_idealSubalgebraOut`,
  `Papers.arxiv_2602_11984.eq_idealSubalgebraIn`,
  `Papers.arxiv_2602_11984.isCompl_idealSubalgebraOut`,
  `Papers.arxiv_2602_11984.ideal_complement_decomposition`.
- **Block symmetry, semisimplicity & Jacobson radical**:
  `Papers.arxiv_2602_11984.axialBlock_eq_of_mem`,
  `Papers.arxiv_2602_11984.axisDominates_symm_of_frobeniusRadical_eq_bot`,
  `Papers.arxiv_2602_11984.axisDominates_iff_axisEquivalent_of_frobeniusRadical_eq_bot`,
  `Papers.arxiv_2602_11984.mem_blockOfClass_iff_mk_eq_of_frobeniusRadical_eq_bot`,
  `Papers.arxiv_2602_11984.mul_eq_zero_of_mem_blockOfClass_of_frobeniusRadical_eq_bot`,
  `Papers.arxiv_2602_11984.setOf_mem_blockOfClass_eq_of_frobeniusRadical_eq_bot`,
  `Papers.arxiv_2602_11984.isPrimitiveAxialAlgebra_blockOfClass_of_frobeniusRadical_eq_bot`,
  `Papers.arxiv_2602_11984.isSimple_blockOfClass_of_frobeniusRadical_eq_bot`,
  `Papers.arxiv_2602_11984.iSupIndep_blockOfClass_of_frobeniusRadical_eq_bot`,
  `Papers.arxiv_2602_11984.isInternal_blockOfClass_of_frobeniusRadical_eq_bot`,
  `Papers.arxiv_2602_11984.semisimple_of_frobeniusRadical_eq_bot`,
  `Papers.arxiv_2602_11984.complementBlock`,
  `Papers.arxiv_2602_11984.isCompl_blockOfClass_complementBlock_of_frobeniusRadical_eq_bot`,
  `Papers.arxiv_2602_11984.isMaximal_complementBlock_of_frobeniusRadical_eq_bot`,
  `Papers.arxiv_2602_11984.iInf_complementBlock_eq_bot_of_frobeniusRadical_eq_bot`,
  `Papers.arxiv_2602_11984.jacobsonRadical_eq_bot_of_frobeniusRadical_eq_bot`,
  `Papers.arxiv_2602_11984.Ryba2D.axisEquivalent_a0_a1_and_radicals_eq_bot`.

## Source correspondence

- `Radical.tex` (`arXiv:2602.11984v1`, Sections 5--6):
  - Section 5:
    - Triviality of $R(A)$ and axis intersection under $A^\perp = 0$ (lines 468--474):
      `Papers.arxiv_2602_11984.apply_self_ne_zero_of_frobeniusRadical_eq_bot`,
      `Papers.arxiv_2602_11984.axialRadical_eq_bot_of_frobeniusRadical_eq_bot`,
      `Papers.arxiv_2602_11984.exists_mem_of_ideal_ne_bot_of_frobeniusRadical_eq_bot`.
    - Magma $M_i$ and subalgebra span (lines 481, 506--507):
      `Papers.arxiv_2602_11984.MulClosure`,
      `Papers.arxiv_2602_11984.mulClosure_subset_adjoin`,
      `Papers.arxiv_2602_11984.adjoin_toSubmodule_eq_span_mulClosure`.
    - `\label{orthogonal to ideal}`:
      `Papers.arxiv_2602_11984.frobenius_eq_zero_of_mem_mulClosure_diff`.
    - `\label{product zero}`: `Papers.arxiv_2602_11984.mul_eq_zero_of_mem_mulClosure`,
      `Papers.arxiv_2602_11984.mul_eq_zero_of_mem_adjoin_inter_diff`.
    - `\label{decomposition}`: `Papers.arxiv_2602_11984.idealSubalgebraIn`,
      `Papers.arxiv_2602_11984.idealSubalgebraOut`,
      `Papers.arxiv_2602_11984.toNonUnitalSubalgebra_idealSubalgebraIn`,
      `Papers.arxiv_2602_11984.toNonUnitalSubalgebra_idealSubalgebraOut`,
      `Papers.arxiv_2602_11984.isCompl_idealSubalgebraIn_idealSubalgebraOut`,
      `Papers.arxiv_2602_11984.eq_idealSubalgebraIn`,
      `Papers.arxiv_2602_11984.isCompl_idealSubalgebraOut`,
      `Papers.arxiv_2602_11984.ideal_complement_decomposition`.
  - Section 6:
    - `\label{equal}` and symmetry of domination (lines 538--553):
      `Papers.arxiv_2602_11984.axialBlock_eq_of_mem`,
      `Papers.arxiv_2602_11984.axisDominates_symm_of_frobeniusRadical_eq_bot`,
      `Papers.arxiv_2602_11984.axisDominates_iff_axisEquivalent_of_frobeniusRadical_eq_bot`,
      `Papers.arxiv_2602_11984.mem_blockOfClass_iff_mk_eq_of_frobeniusRadical_eq_bot`.
    - `\label{semisimple}`:
      `Papers.arxiv_2602_11984.mul_eq_zero_of_mem_blockOfClass_of_frobeniusRadical_eq_bot`,
      `Papers.arxiv_2602_11984.setOf_mem_blockOfClass_eq_of_frobeniusRadical_eq_bot`,
      `Papers.arxiv_2602_11984.isPrimitiveAxialAlgebra_blockOfClass_of_frobeniusRadical_eq_bot`,
      `Papers.arxiv_2602_11984.isSimple_blockOfClass_of_frobeniusRadical_eq_bot`,
      `Papers.arxiv_2602_11984.iSupIndep_blockOfClass_of_frobeniusRadical_eq_bot`,
      `Papers.arxiv_2602_11984.isInternal_blockOfClass_of_frobeniusRadical_eq_bot`,
      `Papers.arxiv_2602_11984.semisimple_of_frobeniusRadical_eq_bot`.
    - Maximal ideals $J_c$ (lines 583--586) & `\label{trivial Jacobson}`:
      `Papers.arxiv_2602_11984.complementBlock`,
      `Papers.arxiv_2602_11984.isCompl_blockOfClass_complementBlock_of_frobeniusRadical_eq_bot`,
      `Papers.arxiv_2602_11984.isMaximal_complementBlock_of_frobeniusRadical_eq_bot`,
      `Papers.arxiv_2602_11984.iInf_complementBlock_eq_bot_of_frobeniusRadical_eq_bot`,
      `Papers.arxiv_2602_11984.jacobsonRadical_eq_bot_of_frobeniusRadical_eq_bot`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_11984

private theorem isScalarTower_of_comm {K A : Type*} [CommRing K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A] :
    IsScalarTower K A A :=
  ⟨fun r x y ↦ by change (r • x) * y = r • (x * y); rw [mul_comm, mul_smul_comm, mul_comm]⟩

/-! ### 1. Multiplicative magma closure and span of generated non-unital subalgebras -/

/-- Inductive multiplicative magma generated by a subset `S` of a magma `A`: all iterated
non-associative products of elements of `S`. -/
inductive MulClosure {A : Type*} [Mul A] (S : Set A) : A → Prop
  /-- Every generator in `S` belongs to `MulClosure S`. -/
  | of_mem {a : A} : a ∈ S → MulClosure S a
  /-- `MulClosure S` is closed under binary multiplication. -/
  | mul {x y : A} : MulClosure S x → MulClosure S y → MulClosure S (x * y)
/-- `MulClosure` is monotone with respect to subset inclusion on generators. -/
theorem MulClosure.mono {A : Type*} [Mul A] {S T : Set A} (hST : S ⊆ T) {x : A}
    (hx : MulClosure S x) : MulClosure T x := by
  induction hx with
  | of_mem ha => exact .of_mem (hST ha)
  | mul _ _ ihx ihy => exact .mul ihx ihy

section MulClosureSpan
variable {K A : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A]
  [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
/-- Every element in the multiplicative magma `MulClosure S` belongs to the non-unital
`K`-subalgebra generated by `S`. -/
theorem mulClosure_subset_adjoin {S : Set A} :
    {x : A | MulClosure S x} ⊆ (NonUnitalAlgebra.adjoin K S : Set A) := by
  intro x hx; induction hx with
  | of_mem ha => exact NonUnitalAlgebra.subset_adjoin K ha
  | mul _ _ ihx ihy => exact mul_mem ihx ihy
variable (K) in
/-- The underlying `K`-submodule of `NonUnitalAlgebra.adjoin K S` is spanned over `K` by the
multiplicative magma `MulClosure S` of non-associative products of elements of `S`. -/
theorem adjoin_toSubmodule_eq_span_mulClosure (S : Set A) :
    (NonUnitalAlgebra.adjoin K S).toSubmodule = Submodule.span K {x : A | MulClosure S x} := by
  let P : Submodule K A := Submodule.span K {x : A | MulClosure S x}
  refine le_antisymm (fun u hu ↦ ?_) (Submodule.span_le.mpr mulClosure_subset_adjoin)
  have hmul : ∀ {x y : A}, x ∈ P → y ∈ P → x * y ∈ P := fun {x y} hx hy ↦
    Submodule.span_induction (p := fun w _ ↦ w * y ∈ P)
      (fun w hw ↦ Submodule.span_induction (p := fun z _ ↦ w * z ∈ P)
        (fun _ hz ↦ Submodule.subset_span (MulClosure.mul hw hz))
        (by rw [mul_zero]; exact P.zero_mem)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact P.add_mem h₁ h₂)
        (fun r _ _ h ↦ by rw [mul_smul_comm]; exact P.smul_mem r h) hy)
      (by rw [zero_mul]; exact P.zero_mem)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact P.add_mem h₁ h₂)
      (fun r _ _ h ↦ by rw [smul_mul_assoc]; exact P.smul_mem r h) hx
  exact NonUnitalAlgebra.adjoin_induction (p := fun w _ ↦ w ∈ P)
    (fun a ha ↦ Submodule.subset_span (MulClosure.of_mem ha))
    (fun _ _ _ _ h₁ h₂ ↦ P.add_mem h₁ h₂) P.zero_mem
    (fun _ _ _ _ h₁ h₂ ↦ hmul h₁ h₂) (fun r _ _ h ↦ P.smul_mem r h) hu
end MulClosureSpan

/-! ### 2. Ideal complements under a non-degenerate Frobenius form -/

section IdealComplement
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
/-- Under a Frobenius form `B` with trivial radical (`frobeniusRadical B = ⊥`), every primitive
$\mathcal{F}$-axis `a` satisfies `B a a ≠ 0`. -/
theorem apply_self_ne_zero_of_frobeniusRadical_eq_bot {F : AxialAlgebra.FusionLaw K} {a : A}
    (ha : AxialAlgebra.IsPrimitiveAxis F a) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥) :
    B a a ≠ 0 := fun h0 ↦ by
  have ha_mem : a ∈ (frobeniusRadicalIdeal hB).toSubmodule :=
    NonAssocAlgebra.Ideal.mem_toSubmodule.mpr
      ((mem_frobeniusRadicalIdeal_iff_apply_self_eq_zero ha hB).mpr h0)
  rw [toSubmodule_frobeniusRadicalIdeal, hnd, Submodule.mem_bot] at ha_mem
  exact ha.ne_zero ha_mem
/-- On a primitive $\mathcal{F}$-axial algebra `(A, X)` admitting a Frobenius form `B` with trivial
radical, the axial radical `axialRadical K X` is trivial (`⊥`). -/
theorem axialRadical_eq_bot_of_frobeniusRadical_eq_bot {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥) :
    axialRadical K X = ⊥ := by
  have hbot : frobeniusRadicalIdeal hB = ⊥ := NonAssocAlgebra.Ideal.toSubmodule_injective
    (by rw [toSubmodule_frobeniusRadicalIdeal, hnd, NonAssocAlgebra.Ideal.toSubmodule_bot])
  exact le_bot_iff.mp (hbot ▸ axialRadical_le_frobeniusRadicalIdeal hAX hB)
/-- On a primitive $\mathcal{F}$-axial algebra `(A, X)` admitting a Frobenius form `B` with trivial
radical, every nonzero two-sided ideal `U ≠ ⊥` contains at least one generating axis from `X`. -/
theorem exists_mem_of_ideal_ne_bot_of_frobeniusRadical_eq_bot {F : AxialAlgebra.FusionLaw K}
    {X : Set A} (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    {U : NonAssocAlgebra.Ideal K A} (hU : U ≠ ⊥) :
    ∃ a ∈ X, a ∈ U := by
  by_contra hall; push Not at hall
  have hle : U ≤ axialRadical K X :=
    (le_axialRadical_iff fun _ ha ↦ hAX.isPrimitiveAxis ha).mpr
      (Set.disjoint_right.mpr fun a haX haU ↦ hall a haX haU)
  rw [axialRadical_eq_bot_of_frobeniusRadical_eq_bot hAX hB hnd, le_bot_iff] at hle
  exact hU hle
/-- If `X` is a set of primitive $\mathcal{F}$-axes, `B` is a Frobenius form on `A`, and `U` is a
two-sided ideal of `A`, then every element `u ∈ U` is `B`-orthogonal to every product `m` in
`MulClosure (X \ (U : Set A))`. -/
theorem frobenius_eq_zero_of_mem_mulClosure_diff {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hX : ∀ a ∈ X, AxialAlgebra.IsPrimitiveAxis F a) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) {U : NonAssocAlgebra.Ideal K A} {u m : A}
    (hu : u ∈ U) (hm : MulClosure (X \ (U : Set A)) m) :
    B u m = 0 := by
  induction hm generalizing u with
  | @of_mem a ha =>
    have hprim := hX a ha.1
    have hproj_mem : AxialAlgebra.axisProj hprim u • a ∈ U := by
      rw [← AxialAlgebra.eigenProj_one_eq_axisProj_smul hprim u]
      exact eigenProj_mem_ideal hprim.isAxis hu 1
    have hproj : AxialAlgebra.axisProj hprim u = 0 := by
      by_contra hne
      have haU := U.smul_mem (AxialAlgebra.axisProj hprim u)⁻¹ hproj_mem
      rw [inv_smul_smul₀ hne] at haU; exact ha.2 haU
    rw [hB.isSymm.eq u a, AxialAlgebra.frobenius_axis_apply hB hprim u, hproj, zero_mul]
  | @mul m' _ _ _ _ ih₂ =>
    rw [← hB.mul_left]; exact ih₂ (U.mul_mem_right hu m')
/-- Under a Frobenius form `B` with trivial radical (`frobeniusRadical B = ⊥`), every product `m₁`
of primitive axes in `X ∩ U` annihilates every product `m₂` of primitive axes in `X \ U`. -/
theorem mul_eq_zero_of_mem_mulClosure {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hX : ∀ a ∈ X, AxialAlgebra.IsPrimitiveAxis F a) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    {U : NonAssocAlgebra.Ideal K A} {m₁ m₂ : A}
    (hm₁ : MulClosure (X ∩ (U : Set A)) m₁) (hm₂ : MulClosure (X \ (U : Set A)) m₂) :
    m₁ * m₂ = 0 := by
  have hm₁U : m₁ ∈ U := by
    induction hm₁ with
    | of_mem ha => exact ha.2
    | mul _ _ ih _ => exact U.mul_mem_right ih _
  have hrad : m₁ * m₂ ∈ AxialAlgebra.frobeniusRadical B :=
    AxialAlgebra.mem_frobeniusRadical_iff.mpr fun y ↦ by
      rw [hB.isSymm.eq (m₁ * m₂) y, ← hB.mul_left y m₁ m₂]
      exact frobenius_eq_zero_of_mem_mulClosure_diff hX hB (U.mul_mem_left y hm₁U) hm₂
  rwa [hnd, Submodule.mem_bot] at hrad

section AdjoinCrossAnnihilation
variable [IsScalarTower K A A]
/-- Under a Frobenius form `B` with trivial radical, the non-unital subalgebras generated by
`X ∩ U` and `X \ U` annihilate one another. -/
theorem mul_eq_zero_of_mem_adjoin_inter_diff {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hX : ∀ a ∈ X, AxialAlgebra.IsPrimitiveAxis F a) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    {U : NonAssocAlgebra.Ideal K A} {u₁ u₂ : A}
    (hu₁ : u₁ ∈ NonUnitalAlgebra.adjoin K (X ∩ (U : Set A)))
    (hu₂ : u₂ ∈ NonUnitalAlgebra.adjoin K (X \ (U : Set A))) :
    u₁ * u₂ = 0 := by
  change u₁ ∈ (NonUnitalAlgebra.adjoin K (X ∩ (U : Set A))).toSubmodule at hu₁
  change u₂ ∈ (NonUnitalAlgebra.adjoin K (X \ (U : Set A))).toSubmodule at hu₂
  rw [adjoin_toSubmodule_eq_span_mulClosure] at hu₁ hu₂
  exact Submodule.span_induction (p := fun w₁ _ ↦ w₁ * u₂ = 0)
    (fun w₁ hw₁ ↦ Submodule.span_induction (p := fun w₂ _ ↦ w₁ * w₂ = 0)
      (fun _ hw₂ ↦ mul_eq_zero_of_mem_mulClosure hX hB hnd hw₁ hw₂) (mul_zero w₁)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add, h₁, h₂, add_zero])
      (fun r _ _ h ↦ by rw [mul_smul_comm, h, smul_zero]) hu₂)
    (zero_mul u₂) (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul, h₁, h₂, add_zero])
    (fun r _ _ h ↦ by rw [smul_mul_assoc, h, smul_zero]) hu₁
end AdjoinCrossAnnihilation

private theorem adjoin_inter_sup_adjoin_diff_eq_top {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    (U : NonAssocAlgebra.Ideal K A) :
    let _ : IsScalarTower K A A := isScalarTower_of_comm
    (NonUnitalAlgebra.adjoin K (X ∩ (U : Set A))).toSubmodule ⊔
      (NonUnitalAlgebra.adjoin K (X \ (U : Set A))).toSubmodule = ⊤ := by
  let _ : IsScalarTower K A A := isScalarTower_of_comm
  set S₁ := NonUnitalAlgebra.adjoin K (X ∩ (U : Set A))
  set S₂ := NonUnitalAlgebra.adjoin K (X \ (U : Set A))
  have hXprim : ∀ a ∈ X, AxialAlgebra.IsPrimitiveAxis F a := fun _ ha ↦ hAX.isPrimitiveAxis ha
  rw [eq_top_iff]; intro u _
  refine hAX.induction (motive := fun w ↦ w ∈ S₁.toSubmodule ⊔ S₂.toSubmodule)
    (fun a haX ↦ ?_) (Submodule.zero_mem _) (fun _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
    (fun x y hx hy ↦ ?_) (fun r _ h ↦ Submodule.smul_mem _ r h) u
  · by_cases haU : a ∈ U
    · exact Submodule.mem_sup_left (NonUnitalAlgebra.subset_adjoin K ⟨haX, haU⟩)
    · exact Submodule.mem_sup_right (NonUnitalAlgebra.subset_adjoin K ⟨haX, haU⟩)
  · rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    have hx₁y₂ : x₁ * y₂ = 0 := mul_eq_zero_of_mem_adjoin_inter_diff hXprim hB hnd hx₁ hy₂
    have hx₂y₁ : x₂ * y₁ = 0 := by
      rw [mul_comm]; exact mul_eq_zero_of_mem_adjoin_inter_diff hXprim hB hnd hy₁ hx₂
    rw [add_mul, mul_add, mul_add, hx₁y₂, hx₂y₁, add_zero, zero_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (S₁.mul_mem hx₁ hy₁))
      (Submodule.mem_sup_right (S₂.mul_mem hx₂ hy₂))
/-- The two-sided ideal $A_1 = \langle X \cap U \rangle_{\mathrm{alg}}$ generated as a non-unital
`K`-subalgebra by the primitive axes of `X` lying inside `U`, under a Frobenius form `B` with
trivial radical. -/
def idealSubalgebraIn {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    (U : NonAssocAlgebra.Ideal K A) : NonAssocAlgebra.Ideal K A :=
  let _ : IsScalarTower K A A := isScalarTower_of_comm
  let S₁ := NonUnitalAlgebra.adjoin K (X ∩ (U : Set A))
  have hmul_left : ∀ a : A, ∀ x ∈ S₁.toSubmodule, a * x ∈ S₁.toSubmodule := fun a x hx ↦ by
    have htop := adjoin_inter_sup_adjoin_diff_eq_top hAX hB hnd U
    rcases Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : a ∈ _) with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    have ha₂x : a₂ * x = 0 := by
      rw [mul_comm]
      exact mul_eq_zero_of_mem_adjoin_inter_diff (fun _ h ↦ hAX.isPrimitiveAxis h) hB hnd hx ha₂
    rw [add_mul, ha₂x, add_zero]; exact S₁.mul_mem ha₁ hx
  NonAssocAlgebra.Ideal.ofMulMem S₁.toSubmodule hmul_left
    fun x hx a ↦ mul_comm x a ▸ hmul_left a x hx
/-- The complementary two-sided ideal $A_2 = \langle X \setminus U \rangle_{\mathrm{alg}}$ generated
as a non-unital `K`-subalgebra by the primitive axes of `X` lying outside `U`, under a Frobenius
form `B` with trivial radical. -/
def idealSubalgebraOut {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    (U : NonAssocAlgebra.Ideal K A) : NonAssocAlgebra.Ideal K A :=
  let _ : IsScalarTower K A A := isScalarTower_of_comm
  let S₂ := NonUnitalAlgebra.adjoin K (X \ (U : Set A))
  have hmul_left : ∀ a : A, ∀ x ∈ S₂.toSubmodule, a * x ∈ S₂.toSubmodule := fun a x hx ↦ by
    have htop := adjoin_inter_sup_adjoin_diff_eq_top hAX hB hnd U
    rcases Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : a ∈ _) with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    have ha₁x : a₁ * x = 0 :=
      mul_eq_zero_of_mem_adjoin_inter_diff (fun _ h ↦ hAX.isPrimitiveAxis h) hB hnd ha₁ hx
    rw [add_mul, ha₁x, zero_add]; exact S₂.mul_mem ha₂ hx
  NonAssocAlgebra.Ideal.ofMulMem S₂.toSubmodule hmul_left
    fun x hx a ↦ mul_comm x a ▸ hmul_left a x hx

section IdealSubalgebraAdjoinAPI
variable [IsScalarTower K A A]
@[simp, grind =] theorem toNonUnitalSubalgebra_idealSubalgebraIn {F : AxialAlgebra.FusionLaw K}
    {X : Set A} (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    (U : NonAssocAlgebra.Ideal K A) :
    (idealSubalgebraIn hAX hB hnd U).toNonUnitalSubalgebra =
      NonUnitalAlgebra.adjoin K (X ∩ (U : Set A)) := by ext; rfl
@[simp, grind =] theorem toSubmodule_idealSubalgebraIn {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    (U : NonAssocAlgebra.Ideal K A) :
    (idealSubalgebraIn hAX hB hnd U).toSubmodule =
      (NonUnitalAlgebra.adjoin K (X ∩ (U : Set A))).toSubmodule := by rfl
@[simp, grind =] theorem mem_idealSubalgebraIn_iff {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    {U : NonAssocAlgebra.Ideal K A} {x : A} :
    x ∈ idealSubalgebraIn hAX hB hnd U ↔ x ∈ NonUnitalAlgebra.adjoin K (X ∩ (U : Set A)) := by
  rw [← NonAssocAlgebra.Ideal.mem_toSubmodule, toSubmodule_idealSubalgebraIn]; rfl
@[simp, grind =] theorem toNonUnitalSubalgebra_idealSubalgebraOut {F : AxialAlgebra.FusionLaw K}
    {X : Set A} (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    (U : NonAssocAlgebra.Ideal K A) :
    (idealSubalgebraOut hAX hB hnd U).toNonUnitalSubalgebra =
      NonUnitalAlgebra.adjoin K (X \ (U : Set A)) := by ext; rfl
@[simp, grind =] theorem toSubmodule_idealSubalgebraOut {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    (U : NonAssocAlgebra.Ideal K A) :
    (idealSubalgebraOut hAX hB hnd U).toSubmodule =
      (NonUnitalAlgebra.adjoin K (X \ (U : Set A))).toSubmodule := by rfl
@[simp, grind =] theorem mem_idealSubalgebraOut_iff {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    {U : NonAssocAlgebra.Ideal K A} {x : A} :
    x ∈ idealSubalgebraOut hAX hB hnd U ↔ x ∈ NonUnitalAlgebra.adjoin K (X \ (U : Set A)) := by
  rw [← NonAssocAlgebra.Ideal.mem_toSubmodule, toSubmodule_idealSubalgebraOut]; rfl
end IdealSubalgebraAdjoinAPI

/-- Span characterization of `(idealSubalgebraIn hAX hB hnd U).toSubmodule` in terms of
`MulClosure (X ∩ U)`. -/
theorem toSubmodule_idealSubalgebraIn_eq_span {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    (U : NonAssocAlgebra.Ideal K A) :
    (idealSubalgebraIn hAX hB hnd U).toSubmodule =
      Submodule.span K {x : A | MulClosure (X ∩ (U : Set A)) x} := by
  let _ : IsScalarTower K A A := isScalarTower_of_comm
  exact adjoin_toSubmodule_eq_span_mulClosure K (X ∩ (U : Set A))
/-- Span characterization of `(idealSubalgebraOut hAX hB hnd U).toSubmodule` in terms of
`MulClosure (X \ U)`. -/
theorem toSubmodule_idealSubalgebraOut_eq_span {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    (U : NonAssocAlgebra.Ideal K A) :
    (idealSubalgebraOut hAX hB hnd U).toSubmodule =
      Submodule.span K {x : A | MulClosure (X \ (U : Set A)) x} := by
  let _ : IsScalarTower K A A := isScalarTower_of_comm
  exact adjoin_toSubmodule_eq_span_mulClosure K (X \ (U : Set A))
/-- Every generating axis `a ∈ X` belonging to `U` lies in `idealSubalgebraIn hAX hB hnd U`. -/
theorem mem_idealSubalgebraIn_of_mem {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    {U : NonAssocAlgebra.Ideal K A} {a : A} (haX : a ∈ X) (haU : a ∈ U) :
    a ∈ idealSubalgebraIn hAX hB hnd U := by
  rw [← NonAssocAlgebra.Ideal.mem_toSubmodule, toSubmodule_idealSubalgebraIn_eq_span]
  exact Submodule.subset_span (MulClosure.of_mem ⟨haX, haU⟩)
/-- Every generating axis `a ∈ X` lying outside `U` belongs to `idealSubalgebraOut hAX hB hnd U`. -/
theorem mem_idealSubalgebraOut_of_mem {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    {U : NonAssocAlgebra.Ideal K A} {a : A} (haX : a ∈ X) (haU : a ∉ U) :
    a ∈ idealSubalgebraOut hAX hB hnd U := by
  rw [← NonAssocAlgebra.Ideal.mem_toSubmodule, toSubmodule_idealSubalgebraOut_eq_span]
  exact Submodule.subset_span (MulClosure.of_mem ⟨haX, haU⟩)
private theorem idealSubalgebraIn_le {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    (U : NonAssocAlgebra.Ideal K A) :
    idealSubalgebraIn hAX hB hnd U ≤ U := by
  let _ : IsScalarTower K A A := isScalarTower_of_comm
  change (idealSubalgebraIn hAX hB hnd U).toSubmodule ≤ U.toSubmodule
  rw [toSubmodule_idealSubalgebraIn]
  exact NonUnitalAlgebra.adjoin_le (s := X ∩ (U : Set A)) (S := U.toNonUnitalSubalgebra)
    Set.inter_subset_right
/-- Under a Frobenius form `B` with trivial radical, `idealSubalgebraIn hAX hB hnd U` and
`idealSubalgebraOut hAX hB hnd U` form complementary `K`-subspaces ($A = A_1 \oplus A_2$). -/
theorem isCompl_idealSubalgebraIn_idealSubalgebraOut {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    (U : NonAssocAlgebra.Ideal K A) :
    IsCompl (idealSubalgebraIn hAX hB hnd U).toSubmodule
      (idealSubalgebraOut hAX hB hnd U).toSubmodule := by
  let _ : IsScalarTower K A A := isScalarTower_of_comm
  set A₁ := idealSubalgebraIn hAX hB hnd U; set A₂ := idealSubalgebraOut hAX hB hnd U
  have hdisj_X : Disjoint ((A₁ ⊓ A₂ : NonAssocAlgebra.Ideal K A) : Set A) X :=
    Set.disjoint_right.mpr fun a haX haI ↦ by
      have hmem : a ∈ A₁ ∧ a ∈ A₂ := NonAssocAlgebra.Ideal.mem_inf.mp haI
      have hsq : a * a = 0 := mul_eq_zero_of_mem_adjoin_inter_diff
        (fun _ h ↦ hAX.isPrimitiveAxis h) hB hnd
        ((mem_idealSubalgebraIn_iff hAX hB hnd).mp hmem.1)
        ((mem_idealSubalgebraOut_iff hAX hB hnd).mp hmem.2)
      rw [(hAX.isPrimitiveAxis haX).mul_self] at hsq
      exact (hAX.isPrimitiveAxis haX).ne_zero hsq
  have hinf_bot : A₁ ⊓ A₂ = ⊥ := by
    have hle := (le_axialRadical_iff fun _ ha ↦ hAX.isPrimitiveAxis ha).mpr hdisj_X
    rwa [axialRadical_eq_bot_of_frobeniusRadical_eq_bot hAX hB hnd, le_bot_iff] at hle
  refine IsCompl.of_eq ?_ (adjoin_inter_sup_adjoin_diff_eq_top hAX hB hnd U)
  rw [← NonAssocAlgebra.Ideal.toSubmodule_inf, hinf_bot, NonAssocAlgebra.Ideal.toSubmodule_bot]
/-- Under a Frobenius form `B` with trivial radical on a primitive $\mathcal{F}$-axial algebra
`(A, X)`, every two-sided ideal `U` coincides with the subalgebra `idealSubalgebraIn hAX hB hnd U`
generated by `X ∩ U`. -/
theorem eq_idealSubalgebraIn {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    (U : NonAssocAlgebra.Ideal K A) :
    U = idealSubalgebraIn hAX hB hnd U := by
  set A₁ := idealSubalgebraIn hAX hB hnd U; set A₂ := idealSubalgebraOut hAX hB hnd U
  have hC := isCompl_idealSubalgebraIn_idealSubalgebraOut hAX hB hnd U
  have hle : A₁ ≤ U := idealSubalgebraIn_le hAX hB hnd U
  have hJ_disj : Disjoint ((U ⊓ A₂ : NonAssocAlgebra.Ideal K A) : Set A) X :=
    Set.disjoint_right.mpr fun a haX haJ ↦ by
      have hmem : a ∈ U ∧ a ∈ A₂ := NonAssocAlgebra.Ideal.mem_inf.mp haJ
      have ha₁ : a ∈ A₁ := mem_idealSubalgebraIn_of_mem hAX hB hnd haX hmem.1
      have ha0 : a ∈ A₁.toSubmodule ⊓ A₂.toSubmodule := ⟨ha₁, hmem.2⟩
      rw [hC.inf_eq_bot, Submodule.mem_bot] at ha0
      exact (hAX.isPrimitiveAxis haX).ne_zero ha0
  have hJ_bot : U ⊓ A₂ = ⊥ := by
    have hJle := (le_axialRadical_iff fun _ ha ↦ hAX.isPrimitiveAxis ha).mpr hJ_disj
    rwa [axialRadical_eq_bot_of_frobeniusRadical_eq_bot hAX hB hnd, le_bot_iff] at hJle
  refine le_antisymm (fun u hu ↦ ?_) hle
  rcases Submodule.mem_sup.mp (hC.sup_eq_top ▸ Submodule.mem_top : u ∈ _) with
    ⟨u₁, hu₁, u₂, hu₂, rfl⟩
  have hu₂_U : u₂ ∈ U := NonAssocAlgebra.Ideal.mem_toSubmodule.mp <| by
    simpa only [add_sub_cancel_left] using U.toSubmodule.sub_mem hu (hle hu₁)
  have hu₂_0 : u₂ = 0 := NonAssocAlgebra.Ideal.mem_bot.mp
    (hJ_bot ▸ NonAssocAlgebra.Ideal.mem_inf.mpr
      ⟨hu₂_U, NonAssocAlgebra.Ideal.mem_toSubmodule.mp hu₂⟩)
  exact NonAssocAlgebra.Ideal.mem_toSubmodule.mp (by simpa only [hu₂_0, add_zero] using hu₁)
/-- Under a Frobenius form `B` with trivial radical, every two-sided ideal `U` is complementary to
`idealSubalgebraOut hAX hB hnd U`. -/
theorem isCompl_idealSubalgebraOut {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    (U : NonAssocAlgebra.Ideal K A) :
    IsCompl U.toSubmodule (idealSubalgebraOut hAX hB hnd U).toSubmodule := by
  nth_rw 1 [eq_idealSubalgebraIn hAX hB hnd U]
  exact isCompl_idealSubalgebraIn_idealSubalgebraOut hAX hB hnd U
/-- Ideal complement decomposition under a non-degenerate Frobenius form: for any two-sided ideal
`U` of a primitive $\mathcal{F}$-axial algebra `(A, X)`, the ideals `A₁ = idealSubalgebraIn` and
`A₂ = idealSubalgebraOut` satisfy `A₁ ⊔ A₂ = ⊤`, `A₁ ⊓ A₂ = ⊥`, and `U = A₁`. -/
theorem ideal_complement_decomposition {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    (U : NonAssocAlgebra.Ideal K A) :
    idealSubalgebraIn hAX hB hnd U ⊔ idealSubalgebraOut hAX hB hnd U = ⊤ ∧
      idealSubalgebraIn hAX hB hnd U ⊓ idealSubalgebraOut hAX hB hnd U = ⊥ ∧
      U = idealSubalgebraIn hAX hB hnd U := by
  have hC := isCompl_idealSubalgebraIn_idealSubalgebraOut hAX hB hnd U
  refine ⟨NonAssocAlgebra.Ideal.toSubmodule_injective ?_,
    NonAssocAlgebra.Ideal.toSubmodule_injective ?_, eq_idealSubalgebraIn hAX hB hnd U⟩
  · rw [NonAssocAlgebra.Ideal.toSubmodule_sup, NonAssocAlgebra.Ideal.toSubmodule_top]
    exact hC.sup_eq_top
  · rw [NonAssocAlgebra.Ideal.toSubmodule_inf, NonAssocAlgebra.Ideal.toSubmodule_bot]
    exact hC.inf_eq_bot
end IdealComplement

/-! ### 3. Symmetry of axis dominance, semisimple block decomposition, and Jacobson radical -/

section ComplementBlockDef
variable (K : Type*) {A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A]
/-- The complementary block sum $J_c = \bigsqcup_{c' \neq c} I_{c'}$ of all block ideals indexed by
equivalence classes `c' ≠ c` in `Quotient (axisEquivSetoid K X)`. -/
def complementBlock (X : Set A) (c : Quotient (axisEquivSetoid K X)) : NonAssocAlgebra.Ideal K A :=
  ⨆ (c' : Quotient (axisEquivSetoid K X)) (_ : c' ≠ c), blockOfClass K X c'
/-- Unfolding characterization of `Papers.arxiv_2602_11984.complementBlock`. -/
theorem complementBlock_def (X : Set A) (c : Quotient (axisEquivSetoid K X)) :
    complementBlock K X c =
      ⨆ (c' : Quotient (axisEquivSetoid K X)) (_ : c' ≠ c), blockOfClass K X c' := by rfl
end ComplementBlockDef

section Semisimplicity
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
/-- Under a Frobenius form `B` with trivial radical on a primitive $\mathcal{F}$-axial algebra
`(A, X)`, if `a, b ∈ X` and `b ∈ axialBlock K a`, then `axialBlock K b = axialBlock K a`. -/
theorem axialBlock_eq_of_mem {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    {a b : A} (ha : a ∈ X) (hb : b ∈ X) (hb_mem : b ∈ axialBlock K a) :
    axialBlock K b = axialBlock K a := by
  have hle : axialBlock K b ≤ axialBlock K a := axialBlock_le_iff.mpr hb_mem
  by_contra hne
  have ha_not : a ∉ axialBlock K b := fun ha_mem ↦
    hne (le_antisymm hle (axialBlock_le_iff.mpr ha_mem))
  set U := axialBlock K b
  have ha_out : a ∈ idealSubalgebraOut hAX hB hnd U :=
    mem_idealSubalgebraOut_of_mem hAX hB hnd ha ha_not
  have hb_out : b ∈ idealSubalgebraOut hAX hB hnd U := (axialBlock_le_iff.mpr ha_out) hb_mem
  have hb_inf : b ∈ U.toSubmodule ⊓ (idealSubalgebraOut hAX hB hnd U).toSubmodule :=
    ⟨self_mem_axialBlock b, hb_out⟩
  rw [(isCompl_idealSubalgebraOut hAX hB hnd U).inf_eq_bot, Submodule.mem_bot] at hb_inf
  exact (hAX.isPrimitiveAxis hb).ne_zero hb_inf
/-- Under a Frobenius form `B` with trivial radical on `(A, X)`, the axis domination relation
`AxisDominates K` is symmetric on `X`. -/
theorem axisDominates_symm_of_frobeniusRadical_eq_bot {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    {a b : A} (ha : a ∈ X) (hb : b ∈ X) (hdom : AxisDominates K a b) :
    AxisDominates K b a := by
  rw [axisDominates_iff_mem] at hdom
  rw [axisDominates_iff, axialBlock_eq_of_mem hAX hB hnd ha hb hdom]
/-- Under a Frobenius form `B` with trivial radical on `(A, X)`, axis domination and axis
equivalence coincide on `X`. -/
theorem axisDominates_iff_axisEquivalent_of_frobeniusRadical_eq_bot {F : AxialAlgebra.FusionLaw K}
    {X : Set A} (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    {a b : A} (ha : a ∈ X) (hb : b ∈ X) :
    AxisDominates K a b ↔ AxisEquivalent K a b := by
  rw [axisEquivalent_iff_dominates]
  exact ⟨fun h ↦ ⟨h, axisDominates_symm_of_frobeniusRadical_eq_bot hAX hB hnd ha hb h⟩, fun h ↦ h.1⟩
/-- Under a Frobenius form `B` with trivial radical on `(A, X)`, a generating axis `b ∈ X` belongs
to `blockOfClass K X c` if and only if its equivalence class `⟦⟨b, hb⟩⟧` equals `c`. -/
theorem mem_blockOfClass_iff_mk_eq_of_frobeniusRadical_eq_bot {F : AxialAlgebra.FusionLaw K}
    {X : Set A} (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    {b : A} (hb : b ∈ X) (c : Quotient (axisEquivSetoid K X)) :
    b ∈ blockOfClass K X c ↔ Quotient.mk (axisEquivSetoid K X) ⟨b, hb⟩ = c := by
  refine Quotient.inductionOn c fun ⟨a, ha⟩ ↦ ?_
  rw [blockOfClass_mk, ← axisDominates_iff_mem,
    axisDominates_iff_axisEquivalent_of_frobeniusRadical_eq_bot hAX hB hnd ha hb, Quotient.eq,
    axisEquivSetoid_rel_iff]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
private theorem blockOfClass_le_idealSubalgebraOut_of_ne {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    {c c' : Quotient (axisEquivSetoid K X)} (hne : c' ≠ c) :
    blockOfClass K X c' ≤ idealSubalgebraOut hAX hB hnd (blockOfClass K X c) := by
  obtain ⟨⟨b, hb⟩, rfl⟩ := Quotient.exists_rep c'
  rw [blockOfClass_mk, axialBlock_le_iff]
  have hb_not : b ∉ blockOfClass K X c := fun hmem ↦
    hne ((mem_blockOfClass_iff_mk_eq_of_frobeniusRadical_eq_bot hAX hB hnd hb c).mp hmem)
  exact mem_idealSubalgebraOut_of_mem hAX hB hnd hb hb_not
/-- Under a Frobenius form `B` with trivial radical on `(A, X)`, elements belonging to distinct
block ideals `blockOfClass K X c` and `blockOfClass K X c'` (`c ≠ c'`) multiply to `0`. -/
theorem mul_eq_zero_of_mem_blockOfClass_of_frobeniusRadical_eq_bot {F : AxialAlgebra.FusionLaw K}
    {X : Set A} (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    {c c' : Quotient (axisEquivSetoid K X)} (hne : c ≠ c') {x y : A}
    (hx : x ∈ blockOfClass K X c) (hy : y ∈ blockOfClass K X c') :
    x * y = 0 :=
  NonAssocAlgebra.Ideal.mul_eq_zero_of_isCompl
    (isCompl_idealSubalgebraOut hAX hB hnd (blockOfClass K X c)) hx
    (blockOfClass_le_idealSubalgebraOut_of_ne hAX hB hnd hne.symm hy)
/-- Under a Frobenius form `B` with trivial radical on `(A, X)`, the axes of `X` lying in
`blockOfClass K X c` are precisely the elements of the equivalence class `c` itself. -/
theorem setOf_mem_blockOfClass_eq_of_frobeniusRadical_eq_bot {F : AxialAlgebra.FusionLaw K}
    {X : Set A} (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    (c : Quotient (axisEquivSetoid K X)) :
    {x : ↥(blockOfClass K X c) | (x : A) ∈ X} =
      {x : ↥(blockOfClass K X c) | ∃ hx : (x : A) ∈ X,
        Quotient.mk (axisEquivSetoid K X) ⟨(x : A), hx⟩ = c} := by
  ext x; simp only [Set.mem_ofPred_eq]
  exact ⟨fun hx ↦ ⟨hx,
      (mem_blockOfClass_iff_mk_eq_of_frobeniusRadical_eq_bot hAX hB hnd hx c).mp x.2⟩,
    fun ⟨hx, _⟩ ↦ hx⟩
/-- Under a Frobenius form `B` with trivial radical on `(A, X)`, every block ideal
`↥(blockOfClass K X c)` is a primitive $\mathcal{F}$-axial algebra generated by its intersection
with `X` (equivalently, by the axis equivalence class `c`). -/
theorem isPrimitiveAxialAlgebra_blockOfClass_of_frobeniusRadical_eq_bot
    {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    (c : Quotient (axisEquivSetoid K X)) :
    AxialAlgebra.IsPrimitiveAxialAlgebra K F {x : ↥(blockOfClass K X c) | (x : A) ∈ X} :=
  isPrimitiveAxialAlgebra_ideal_of_isCompl
    (isCompl_idealSubalgebraOut hAX hB hnd (blockOfClass K X c)) hAX fun b hbX ↦ by
      by_cases hb : b ∈ blockOfClass K X c
      · exact Or.inl hb
      · exact Or.inr (mem_idealSubalgebraOut_of_mem hAX hB hnd hbX hb)
/-- Under a Frobenius form `B` with trivial radical on `(A, X)`, every block ideal
`↥(blockOfClass K X c)` is a simple `K`-algebra. -/
theorem isSimple_blockOfClass_of_frobeniusRadical_eq_bot {F : AxialAlgebra.FusionLaw K}
    {X : Set A} (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    (c : Quotient (axisEquivSetoid K X)) :
    NonAssocAlgebra.IsSimple K ↥(blockOfClass K X c) := by
  obtain ⟨⟨a, ha⟩, rfl⟩ := Quotient.exists_rep c
  set U := blockOfClass K X (Quotient.mk (axisEquivSetoid K X) ⟨a, ha⟩)
  have hU_eq : U = axialBlock K a := blockOfClass_mk ⟨a, ha⟩
  have haU : a ∈ U := hU_eq ▸ self_mem_axialBlock a
  have hC := isCompl_idealSubalgebraOut hAX hB hnd U
  rw [NonAssocAlgebra.isSimple_iff, NonAssocAlgebra.isNonZeroMul_iff]
  refine ⟨⟨⟨a, haU⟩, ⟨a, haU⟩, fun h0 ↦ (hAX.isPrimitiveAxis ha).ne_zero <| by
    simpa only [MulMemClass.coe_mul, ZeroMemClass.coe_zero,
      (hAX.isPrimitiveAxis ha).mul_self] using congrArg Subtype.val h0⟩, fun p hp ↦ ?_⟩
  have hp_two := (NonAssocAlgebra.isTwoSidedIdealSubmodule_iff K p).mp hp
  let K₀ : NonAssocAlgebra.Ideal K ↥U := NonAssocAlgebra.Ideal.ofMulMem p
    ((NonAssocAlgebra.isLeftIdealSubmodule_iff K p).mp hp_two.1)
    ((NonAssocAlgebra.isRightIdealSubmodule_iff K p).mp hp_two.2)
  set L : NonAssocAlgebra.Ideal K A := NonAssocAlgebra.Ideal.liftOfIsCompl hC K₀
  by_cases hex : ∃ b ∈ X, b ∈ L
  · right; rcases hex with ⟨b, hbX, hbL⟩
    have hb_mem : b ∈ axialBlock K a := hU_eq ▸ NonAssocAlgebra.Ideal.liftOfIsCompl_le hC K₀ hbL
    have hU_le_L : U ≤ L := by
      rw [hU_eq, ← axialBlock_eq_of_mem hAX hB hnd ha hbX hb_mem, axialBlock_le_iff]; exact hbL
    rw [eq_top_iff]; intro x _
    rcases NonAssocAlgebra.Ideal.mem_liftOfIsCompl.mp (hU_le_L x.2) with ⟨y, hy, hyx⟩
    exact (Subtype.ext hyx : y = x) ▸ hy
  · left; push Not at hex
    have hL_bot : L = ⊥ := by
      have hle := (le_axialRadical_iff fun _ hd ↦ hAX.isPrimitiveAxis hd).mpr
        (Set.disjoint_right.mpr fun d hdX hdL ↦ hex d hdX hdL)
      rwa [axialRadical_eq_bot_of_frobeniusRadical_eq_bot hAX hB hnd, le_bot_iff] at hle
    rw [eq_bot_iff]; intro x hx
    have hxL : (x : A) ∈ L := NonAssocAlgebra.Ideal.mem_liftOfIsCompl.mpr ⟨x, hx, rfl⟩
    rw [hL_bot, NonAssocAlgebra.Ideal.mem_bot] at hxL
    exact (Submodule.mem_bot K).mpr (Subtype.ext hxL)
/-- Under a Frobenius form `B` with trivial radical on `(A, X)`, each block ideal
`blockOfClass K X c` and its complementary block sum `complementBlock K X c` form complementary
`K`-subspaces ($A = I_c \oplus J_c$). -/
theorem isCompl_blockOfClass_complementBlock_of_frobeniusRadical_eq_bot
    {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    (c : Quotient (axisEquivSetoid K X)) :
    IsCompl (blockOfClass K X c).toSubmodule (complementBlock K X c).toSubmodule := by
  have hle_out : complementBlock K X c ≤ idealSubalgebraOut hAX hB hnd (blockOfClass K X c) := by
    rw [complementBlock_def]
    exact iSup₂_le fun _ hne ↦ blockOfClass_le_idealSubalgebraOut_of_ne hAX hB hnd hne
  have hdisj : Disjoint (blockOfClass K X c).toSubmodule (complementBlock K X c).toSubmodule :=
    (isCompl_idealSubalgebraOut hAX hB hnd (blockOfClass K X c)).disjoint.mono_right hle_out
  have hsup : blockOfClass K X c ⊔ complementBlock K X c = ⊤ := by
    rw [eq_top_iff, ← biSup_blockOfClass_eq_top hAX.isAxialAlgebra, complementBlock_def]
    refine iSup_le fun c' ↦ ?_
    by_cases hc : c' = c
    · subst hc; exact le_sup_left
    · exact (le_iSup₂_of_le (f := fun d (_ : d ≠ c) ↦ blockOfClass K X d) c' hc le_rfl).trans
        le_sup_right
  refine IsCompl.mk hdisj (codisjoint_iff.mpr ?_)
  rw [← NonAssocAlgebra.Ideal.toSubmodule_sup, hsup, NonAssocAlgebra.Ideal.toSubmodule_top]
/-- Under a Frobenius form `B` with trivial radical on `(A, X)`, the block submodules
`(blockOfClass K X c).toSubmodule` form an independent family (`iSupIndep`). -/
theorem iSupIndep_blockOfClass_of_frobeniusRadical_eq_bot {F : AxialAlgebra.FusionLaw K}
    {X : Set A} (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥) :
    iSupIndep fun c : Quotient (axisEquivSetoid K X) ↦ (blockOfClass K X c).toSubmodule := by
  refine iSupIndep_def.mpr fun c ↦ ?_
  have hJ : (complementBlock K X c).toSubmodule =
      ⨆ (c' : Quotient (axisEquivSetoid K X)) (_ : c' ≠ c), (blockOfClass K X c').toSubmodule := by
    simp only [complementBlock_def, NonAssocAlgebra.Ideal.toSubmodule_iSup]
  rw [← hJ]
  exact (isCompl_blockOfClass_complementBlock_of_frobeniusRadical_eq_bot hAX hB hnd c).disjoint

section InternalDirectSum
/-- Under a Frobenius form `B` with trivial radical on `(A, X)`, `A` is the internal direct sum
$A = \bigoplus_{c \in C} I_c$ of the block ideals `blockOfClass K X c`. -/
theorem isInternal_blockOfClass_of_frobeniusRadical_eq_bot {F : AxialAlgebra.FusionLaw K}
    {X : Set A} {instDec : DecidableEq (Quotient (axisEquivSetoid K X))}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥) :
    DirectSum.IsInternal
      fun c : Quotient (axisEquivSetoid K X) ↦ (blockOfClass K X c).toSubmodule := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_blockOfClass_of_frobeniusRadical_eq_bot hAX hB hnd, ?_⟩
  rw [← NonAssocAlgebra.Ideal.toSubmodule_iSup, biSup_blockOfClass_eq_top hAX.isAxialAlgebra,
    NonAssocAlgebra.Ideal.toSubmodule_top]
/-- Semisimplicity theorem for primitive axial algebras with a non-degenerate Frobenius form:
distinct block ideals annihilate one another ($I_c I_{c'} = 0$ for $c \neq c'$), each pair
$(I_c, c)$ is a simple primitive $\mathcal{F}$-axial algebra, and $A = \bigoplus_{c \in C} I_c$. -/
theorem semisimple_of_frobeniusRadical_eq_bot {F : AxialAlgebra.FusionLaw K} {X : Set A}
    {instDec : DecidableEq (Quotient (axisEquivSetoid K X))}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥) :
    (∀ ⦃c c' : Quotient (axisEquivSetoid K X)⦄, c ≠ c' →
      ∀ ⦃x y : A⦄, x ∈ blockOfClass K X c → y ∈ blockOfClass K X c' → x * y = 0) ∧
    (∀ c : Quotient (axisEquivSetoid K X),
      AxialAlgebra.IsPrimitiveAxialAlgebra K F
        {x : ↥(blockOfClass K X c) | ∃ hx : (x : A) ∈ X,
          Quotient.mk (axisEquivSetoid K X) ⟨(x : A), hx⟩ = c} ∧
        NonAssocAlgebra.IsSimple K ↥(blockOfClass K X c)) ∧
    DirectSum.IsInternal
      fun c : Quotient (axisEquivSetoid K X) ↦ (blockOfClass K X c).toSubmodule :=
  ⟨fun _ _ hne _ _ hx hy ↦
      mul_eq_zero_of_mem_blockOfClass_of_frobeniusRadical_eq_bot hAX hB hnd hne hx hy,
    fun c ↦ ⟨setOf_mem_blockOfClass_eq_of_frobeniusRadical_eq_bot hAX hB hnd c ▸
        isPrimitiveAxialAlgebra_blockOfClass_of_frobeniusRadical_eq_bot hAX hB hnd c,
      isSimple_blockOfClass_of_frobeniusRadical_eq_bot hAX hB hnd c⟩,
    isInternal_blockOfClass_of_frobeniusRadical_eq_bot hAX hB hnd⟩
end InternalDirectSum

/-- Under a Frobenius form `B` with trivial radical on `(A, X)`, every complementary block sum
`complementBlock K X c` ($J_c = \bigsqcup_{c' \neq c} I_{c'}$) is a maximal two-sided ideal of
`A`. -/
theorem isMaximal_complementBlock_of_frobeniusRadical_eq_bot {F : AxialAlgebra.FusionLaw K}
    {X : Set A} (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥)
    (c : Quotient (axisEquivSetoid K X)) :
    (complementBlock K X c).IsMaximal := by
  have hIJ := isCompl_blockOfClass_complementBlock_of_frobeniusRadical_eq_bot hAX hB hnd c
  have hS : NonAssocAlgebra.IsSimple K (A ⧸ complementBlock K X c) :=
    (NonAssocAlgebra.isSimple_congr (NonAssocAlgebra.Ideal.quotientEquivOfIsCompl hIJ)).mpr
      (isSimple_blockOfClass_of_frobeniusRadical_eq_bot hAX hB hnd c)
  exact (complementBlock K X c).isMaximal_of_isSimple_quotient hS
/-- Under a Frobenius form `B` with trivial radical on `(A, X)`, the intersection
`⨅ c, complementBlock K X c` of all complementary maximal ideals $J_c$ is trivial (`⊥`). -/
theorem iInf_complementBlock_eq_bot_of_frobeniusRadical_eq_bot {F : AxialAlgebra.FusionLaw K}
    {X : Set A} (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥) :
    (⨅ c : Quotient (axisEquivSetoid K X), complementBlock K X c) = ⊥ := by
  classical
  let e := NonAssocAlgebra.idealOrderIsoSet (blockOfClass K X)
    (isInternal_blockOfClass_of_frobeniusRadical_eq_bot hAX hB hnd)
    (isSimple_blockOfClass_of_frobeniusRadical_eq_bot hAX hB hnd)
  apply e.injective; rw [map_bot]
  refine Set.eq_empty_of_forall_notMem fun c hc ↦ ?_
  have hJ : complementBlock K X c = e.symm {c}ᶜ := by
    rw [NonAssocAlgebra.idealOrderIsoSet_symm_apply, complementBlock_def]; rfl
  have hle : e (⨅ d, complementBlock K X d) ≤ e (complementBlock K X c) :=
    e.monotone (iInf_le (complementBlock K X) c)
  rw [hJ, e.apply_symm_apply] at hle; exact hle hc rfl
/-- On any primitive $\mathcal{F}$-axial algebra `(A, X)` admitting a Frobenius form `B` with
trivial radical (`frobeniusRadical B = ⊥`), the Jacobson radical `jacobsonRadical K A` vanishes. -/
theorem jacobsonRadical_eq_bot_of_frobeniusRadical_eq_bot {F : AxialAlgebra.FusionLaw K}
    {X : Set A} (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hnd : AxialAlgebra.frobeniusRadical B = ⊥) :
    NonAssocAlgebra.jacobsonRadical K A = ⊥ := by
  refine le_bot_iff.mp ?_
  rw [← iInf_complementBlock_eq_bot_of_frobeniusRadical_eq_bot hAX hB hnd]
  exact le_iInf fun c ↦ NonAssocAlgebra.jacobsonRadical_le_of_isMaximal
    (isMaximal_complementBlock_of_frobeniusRadical_eq_bot hAX hB hnd c)
end Semisimplicity

/-! ### 4. Concrete benchmark instantiation on `Ryba2D` -/

namespace Ryba2D
/-- Intended-domain verification on the 2-dimensional `{1, -1}`-axial algebra `Ryba2D` over `ℚ`:
its two distinct primitive axes `a0` and `a1` are block-equivalent, and both `axialRadical` and
`jacobsonRadical` vanish. -/
theorem axisEquivalent_a0_a1_and_radicals_eq_bot :
    AxisEquivalent ℚ a0 a1 ∧ axialRadical ℚ axes = ⊥ ∧
      NonAssocAlgebra.jacobsonRadical ℚ Ryba2D = ⊥ :=
  ⟨by
    have ha0X : a0 ∈ axes := by rw [axes_def]; exact Set.mem_insert a0 {a1}
    have ha1X : a1 ∈ axes := by
      rw [axes_def]; exact Set.mem_insert_of_mem a0 (Set.mem_singleton a1)
    by_contra hne
    have hne_cls : Quotient.mk (axisEquivSetoid ℚ axes) ⟨a0, ha0X⟩ ≠
        Quotient.mk (axisEquivSetoid ℚ axes) ⟨a1, ha1X⟩ := fun hEq ↦
      hne ((axisEquivSetoid_rel_iff ℚ).mp (Quotient.exact hEq))
    have hmul0 : a0 * a1 = 0 := mul_eq_zero_of_mem_blockOfClass_of_frobeniusRadical_eq_bot
      isPrimitiveAxialAlgebra isFrobeniusForm frobeniusRadical_eq_bot hne_cls
      (by rw [blockOfClass_mk]; exact self_mem_axialBlock a0)
      (by rw [blockOfClass_mk]; exact self_mem_axialBlock a1)
    exact zero_notMem_rybaFusionLaw (zero_mem_and_zero_mem_star_of_mul_eq_zero
      isPrimitiveAxis_a0.isAxis isPrimitiveAxis_a1.ne_zero isPrimitiveAxis_a1.mul_self hmul0).1,
    axialRadical_eq_bot_of_frobeniusRadical_eq_bot isPrimitiveAxialAlgebra isFrobeniusForm
      frobeniusRadical_eq_bot,
    jacobsonRadical_eq_bot_of_frobeniusRadical_eq_bot isPrimitiveAxialAlgebra isFrobeniusForm
      frobeniusRadical_eq_bot⟩
end Ryba2D

end Papers.arxiv_2602_11984
