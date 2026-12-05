module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Plakosh, O. O. Pypka, "Dedekind
   Poisson Algebras over Arbitrary Fields", arXiv:2609.13767, https://arxiv.org/abs/2609.13767.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13767.NilPartAndLie

/-!
# Canonical Type (I) and Type (II) Poisson Algebra Models (Sections 5–6)

Canonical structure predicates and concrete carrier constructions for *Dedekind Poisson Algebras
over Arbitrary Fields* (`arXiv:2609.13767`) by A. I. Plakosh and O. O. Pypka.

## Main declarations

- `Papers.arxiv_2609_13767.IsCanonicalTypeI`,
  `Papers.arxiv_2609_13767.IsCanonicalTypeII`: canonical decompositions for Type (I)
  ($E \oplus Z$, zero bracket) and Type (II) ($E \oplus Z \oplus V \oplus F c$, $V \neq 0$, forms
  $(\beta, \omega)$ with $\beta$ symmetric anisotropic and $\omega$ alternating).
- `Papers.arxiv_2609_13767.TypeIPoisson`: concrete non-unital commutative associative algebra
  carrier for canonical Type (I) algebras (`E ⊕ Z`).
- `Papers.arxiv_2609_13767.TypeIISpace`, `Papers.arxiv_2609_13767.typeIIMul`,
  `Papers.arxiv_2609_13767.typeIIBracket`: concrete canonical Type (II) algebra carrier
  (`E ⊕ Z ⊕ V ⊕ F c`) and multiplication/bracket structures determined by $(\beta, \omega)$.
- `Papers.arxiv_2609_13767.rem_no_compatibility`: arbitrary symmetric $\beta$ and alternating
  $\omega$ define a non-unital Poisson bracket on `TypeIISpace` with no hidden compatibility
  constraint.

## Source correspondence

From `dedekind_poisson_algebras.tex`:
- Remark `\label{rem:no-compatibility}`: `Papers.arxiv_2609_13767.rem_no_compatibility`.
- Theorem `\label{thm:main}` (canonical types and concrete multiplication tables):
  `Papers.arxiv_2609_13767.IsCanonicalTypeI`,
  `Papers.arxiv_2609_13767.IsCanonicalTypeII`,
  `Papers.arxiv_2609_13767.TypeIPoisson`, `Papers.arxiv_2609_13767.TypeIISpace`,
  `Papers.arxiv_2609_13767.typeIIMul`, `Papers.arxiv_2609_13767.typeIIBracket`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_13767

section CanonicalPredicates

variable (F P : Type*) [Field F] [NonUnitalCommRing P] [Module F P]

/-- Canonical Type (I) structure predicate on a commutative associative algebra `P` with
`F`-bilinear bracket `B`: `P = E ⊕ Z` where `E = 0` or `E = F e` (`e^2 = e`, `e Z = 0`),
`Z^2 = 0`, and `B = 0`. -/
def IsCanonicalTypeI (B : P →ₗ[F] P →ₗ[F] P) : Prop :=
  ∃ (E Z : Submodule F P), IsCompl E Z ∧
    (E = ⊥ ∨ ∃ e : P, e ≠ 0 ∧ e * e = e ∧ E = Submodule.span F {e} ∧
      ∀ z ∈ Z, e * z = 0) ∧
    (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ * z₂ = 0) ∧
    (∀ x y : P, B x y = 0)

/-- Definitional unfolding of `Papers.arxiv_2609_13767.IsCanonicalTypeI`. -/
theorem isCanonicalTypeI_def (B : P →ₗ[F] P →ₗ[F] P) :
    IsCanonicalTypeI F P B =
      (∃ (E Z : Submodule F P), IsCompl E Z ∧
        (E = ⊥ ∨ ∃ e : P, e ≠ 0 ∧ e * e = e ∧ E = Submodule.span F {e} ∧
          ∀ z ∈ Z, e * z = 0) ∧
        (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ * z₂ = 0) ∧
        (∀ x y : P, B x y = 0)) := rfl

/-- Characterization of `Papers.arxiv_2609_13767.IsCanonicalTypeI`. -/
@[simp, grind =]
theorem isCanonicalTypeI_iff {B : P →ₗ[F] P →ₗ[F] P} :
    IsCanonicalTypeI F P B ↔
      ∃ (E Z : Submodule F P), IsCompl E Z ∧
        (E = ⊥ ∨ ∃ e : P, e ≠ 0 ∧ e * e = e ∧ E = Submodule.span F {e} ∧
          ∀ z ∈ Z, e * z = 0) ∧
        (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ * z₂ = 0) ∧
        (∀ x y : P, B x y = 0) := Iff.rfl

/-- Canonical Type (II) structure predicate on `(P, B)`: `P = E ⊕ Z ⊕ V ⊕ F c` with `V ≠ 0`,
`c ≠ 0`, `E = 0` or `E = F e` (`e^2 = e`), symmetric anisotropic `β : BilinForm F V`, alternating
`ω : BilinForm F V`, `u * v = β u v • c`, `B u v = ω u v • c` for `u, v ∈ V`, and zero products
and brackets elsewhere. -/
def IsCanonicalTypeII (B : P →ₗ[F] P →ₗ[F] P) : Prop :=
  ∃ (E Z V : Submodule F P) (c : P) (β ω : LinearMap.BilinForm F V),
    c ≠ 0 ∧
    Z ⊓ Submodule.span F {c} = ⊥ ∧
    V ⊓ (Z ⊔ Submodule.span F {c}) = ⊥ ∧
    IsCompl E (V ⊔ (Z ⊔ Submodule.span F {c})) ∧
    Nontrivial V ∧
    (E = ⊥ ∨ ∃ e : P, e ≠ 0 ∧ e * e = e ∧ E = Submodule.span F {e} ∧
      (∀ x ∈ V ⊔ (Z ⊔ Submodule.span F {c}), e * x = 0) ∧
      (∀ p : P, B e p = 0 ∧ B p e = 0)) ∧
    β.IsSymm ∧ (∀ v : V, v ≠ 0 → β v v ≠ 0) ∧ ω.IsAlt ∧
    (∀ u v : V, (u : P) * (v : P) = β u v • c ∧ B (u : P) (v : P) = ω u v • c) ∧
    (∀ z ∈ Z, ∀ p : P, z * p = 0 ∧ B z p = 0 ∧ B p z = 0) ∧
    (∀ p : P, c * p = 0 ∧ B c p = 0 ∧ B p c = 0)

/-- Definitional unfolding of `Papers.arxiv_2609_13767.IsCanonicalTypeII`. -/
theorem isCanonicalTypeII_def (B : P →ₗ[F] P →ₗ[F] P) :
    IsCanonicalTypeII F P B =
      (∃ (E Z V : Submodule F P) (c : P) (β ω : LinearMap.BilinForm F V),
        c ≠ 0 ∧
        Z ⊓ Submodule.span F {c} = ⊥ ∧
        V ⊓ (Z ⊔ Submodule.span F {c}) = ⊥ ∧
        IsCompl E (V ⊔ (Z ⊔ Submodule.span F {c})) ∧
        Nontrivial V ∧
        (E = ⊥ ∨ ∃ e : P, e ≠ 0 ∧ e * e = e ∧ E = Submodule.span F {e} ∧
          (∀ x ∈ V ⊔ (Z ⊔ Submodule.span F {c}), e * x = 0) ∧
          (∀ p : P, B e p = 0 ∧ B p e = 0)) ∧
        β.IsSymm ∧ (∀ v : V, v ≠ 0 → β v v ≠ 0) ∧ ω.IsAlt ∧
        (∀ u v : V, (u : P) * (v : P) = β u v • c ∧ B (u : P) (v : P) = ω u v • c) ∧
        (∀ z ∈ Z, ∀ p : P, z * p = 0 ∧ B z p = 0 ∧ B p z = 0) ∧
        (∀ p : P, c * p = 0 ∧ B c p = 0 ∧ B p c = 0)) := rfl

/-- Characterization of `Papers.arxiv_2609_13767.IsCanonicalTypeII`. -/
@[simp, grind =]
theorem isCanonicalTypeII_iff {B : P →ₗ[F] P →ₗ[F] P} :
    IsCanonicalTypeII F P B ↔
      ∃ (E Z V : Submodule F P) (c : P) (β ω : LinearMap.BilinForm F V),
        c ≠ 0 ∧
        Z ⊓ Submodule.span F {c} = ⊥ ∧
        V ⊓ (Z ⊔ Submodule.span F {c}) = ⊥ ∧
        IsCompl E (V ⊔ (Z ⊔ Submodule.span F {c})) ∧
        Nontrivial V ∧
        (E = ⊥ ∨ ∃ e : P, e ≠ 0 ∧ e * e = e ∧ E = Submodule.span F {e} ∧
          (∀ x ∈ V ⊔ (Z ⊔ Submodule.span F {c}), e * x = 0) ∧
          (∀ p : P, B e p = 0 ∧ B p e = 0)) ∧
        β.IsSymm ∧ (∀ v : V, v ≠ 0 → β v v ≠ 0) ∧ ω.IsAlt ∧
        (∀ u v : V, (u : P) * (v : P) = β u v • c ∧ B (u : P) (v : P) = ω u v • c) ∧
        (∀ z ∈ Z, ∀ p : P, z * p = 0 ∧ B z p = 0 ∧ B p z = 0) ∧
        (∀ p : P, c * p = 0 ∧ B c p = 0 ∧ B p c = 0) := Iff.rfl

end CanonicalPredicates

section ConcreteCarriers

/-- Genuine concrete carrier for a canonical Type (I) Dedekind Poisson algebra
`E ⊕ Z`, where `E = 0` (`hasIdem = false`) or `E = F e` (`hasIdem = true`), with `Z` an
arbitrary `F`-vector space carrying zero multiplication and zero bracket. -/
@[ext]
structure TypeIPoisson (F : Type*) (hasIdem : Bool) (Z : Type*) where
  /-- Idempotent coordinate (`Fin 1 → F` when `hasIdem = true`, `Fin 0 → F` when `false`). -/
  idem : Fin (if hasIdem then 1 else 0) → F
  /-- Associative-zero, Lie-central summand `Z`. -/
  zeroPart : Z

namespace TypeIPoisson

section Instances

variable {F : Type*} {hasIdem : Bool} {Z : Type*}

instance [Zero F] [Zero Z] : Zero (TypeIPoisson F hasIdem Z) := ⟨⟨0, 0⟩⟩
instance [Add F] [Add Z] : Add (TypeIPoisson F hasIdem Z) :=
  ⟨fun x y ↦ ⟨x.idem + y.idem, x.zeroPart + y.zeroPart⟩⟩
instance [Neg F] [Neg Z] : Neg (TypeIPoisson F hasIdem Z) :=
  ⟨fun x ↦ ⟨-x.idem, -x.zeroPart⟩⟩
instance [Sub F] [Sub Z] : Sub (TypeIPoisson F hasIdem Z) :=
  ⟨fun x y ↦ ⟨x.idem - y.idem, x.zeroPart - y.zeroPart⟩⟩
instance [SMul ℕ F] [SMul ℕ Z] : SMul ℕ (TypeIPoisson F hasIdem Z) :=
  ⟨fun n x ↦ ⟨n • x.idem, n • x.zeroPart⟩⟩
instance [SMul ℤ F] [SMul ℤ Z] : SMul ℤ (TypeIPoisson F hasIdem Z) :=
  ⟨fun n x ↦ ⟨n • x.idem, n • x.zeroPart⟩⟩
instance [Mul F] [SMul F Z] : SMul F (TypeIPoisson F hasIdem Z) :=
  ⟨fun r x ↦ ⟨r • x.idem, r • x.zeroPart⟩⟩
instance [Mul F] [Zero Z] : Mul (TypeIPoisson F hasIdem Z) :=
  ⟨fun x y ↦ ⟨x.idem * y.idem, 0⟩⟩

@[simp] lemma zero_idem [Zero F] [Zero Z] : (0 : TypeIPoisson F hasIdem Z).idem = 0 := rfl
@[simp] lemma zero_zeroPart [Zero F] [Zero Z] :
    (0 : TypeIPoisson F hasIdem Z).zeroPart = 0 := rfl
@[simp] lemma add_idem [Add F] [Add Z] (x y : TypeIPoisson F hasIdem Z) :
    (x + y).idem = x.idem + y.idem := rfl
@[simp] lemma add_zeroPart [Add F] [Add Z] (x y : TypeIPoisson F hasIdem Z) :
    (x + y).zeroPart = x.zeroPart + y.zeroPart := rfl
@[simp] lemma neg_idem [Neg F] [Neg Z] (x : TypeIPoisson F hasIdem Z) :
    (-x).idem = -x.idem := rfl
@[simp] lemma neg_zeroPart [Neg F] [Neg Z] (x : TypeIPoisson F hasIdem Z) :
    (-x).zeroPart = -x.zeroPart := rfl
@[simp] lemma sub_idem [Sub F] [Sub Z] (x y : TypeIPoisson F hasIdem Z) :
    (x - y).idem = x.idem - y.idem := rfl
@[simp] lemma sub_zeroPart [Sub F] [Sub Z] (x y : TypeIPoisson F hasIdem Z) :
    (x - y).zeroPart = x.zeroPart - y.zeroPart := rfl
@[simp] lemma nsmul_idem [SMul ℕ F] [SMul ℕ Z] (n : ℕ) (x : TypeIPoisson F hasIdem Z) :
    (n • x).idem = n • x.idem := rfl
@[simp] lemma nsmul_zeroPart [SMul ℕ F] [SMul ℕ Z] (n : ℕ) (x : TypeIPoisson F hasIdem Z) :
    (n • x).zeroPart = n • x.zeroPart := rfl
@[simp] lemma zsmul_idem [SMul ℤ F] [SMul ℤ Z] (n : ℤ) (x : TypeIPoisson F hasIdem Z) :
    (n • x).idem = n • x.idem := rfl
@[simp] lemma zsmul_zeroPart [SMul ℤ F] [SMul ℤ Z] (n : ℤ) (x : TypeIPoisson F hasIdem Z) :
    (n • x).zeroPart = n • x.zeroPart := rfl
@[simp] lemma smul_idem [Mul F] [SMul F Z] (r : F) (x : TypeIPoisson F hasIdem Z) :
    (r • x).idem = r • x.idem := rfl
@[simp] lemma smul_zeroPart [Mul F] [SMul F Z] (r : F) (x : TypeIPoisson F hasIdem Z) :
    (r • x).zeroPart = r • x.zeroPart := rfl
@[simp] lemma mul_idem [Mul F] [Zero Z] (x y : TypeIPoisson F hasIdem Z) :
    (x * y).idem = x.idem * y.idem := rfl
@[simp] lemma mul_zeroPart [Mul F] [Zero Z] (x y : TypeIPoisson F hasIdem Z) :
    (x * y).zeroPart = 0 := rfl

end Instances

section AlgInstances

variable {F : Type*} [Field F] {hasIdem : Bool} {Z : Type*} [AddCommGroup Z] [Module F Z]

instance : AddCommGroup (TypeIPoisson F hasIdem Z) where
  add_assoc a b c := TypeIPoisson.ext (add_assoc a.idem b.idem c.idem) (add_assoc _ _ _)
  zero_add a := TypeIPoisson.ext (zero_add a.idem) (zero_add _)
  add_zero a := TypeIPoisson.ext (add_zero a.idem) (add_zero _)
  nsmul := (· • ·)
  nsmul_zero x := TypeIPoisson.ext (zero_smul ℕ x.idem) (zero_smul ℕ _)
  nsmul_succ n x := TypeIPoisson.ext (succ_nsmul x.idem n) (succ_nsmul _ n)
  zsmul := (· • ·)
  zsmul_zero' x := TypeIPoisson.ext (zero_smul ℤ x.idem) (zero_smul ℤ _)
  zsmul_succ' n x := TypeIPoisson.ext (SubNegMonoid.zsmul_succ' n x.idem)
    (SubNegMonoid.zsmul_succ' n x.zeroPart)
  zsmul_neg' n x := TypeIPoisson.ext (SubNegMonoid.zsmul_neg' n x.idem)
    (SubNegMonoid.zsmul_neg' n x.zeroPart)
  neg_add_cancel a := TypeIPoisson.ext (neg_add_cancel a.idem) (neg_add_cancel _)
  add_comm a b := TypeIPoisson.ext (add_comm a.idem b.idem) (add_comm _ _)
  sub_eq_add_neg a b := TypeIPoisson.ext (sub_eq_add_neg a.idem b.idem) (sub_eq_add_neg _ _)

instance : Module F (TypeIPoisson F hasIdem Z) where
  one_smul x := TypeIPoisson.ext (one_smul F x.idem) (one_smul F _)
  mul_smul r s x := TypeIPoisson.ext (mul_smul r s x.idem) (mul_smul r s _)
  smul_zero r := TypeIPoisson.ext (smul_zero r) (smul_zero r)
  smul_add r x y := TypeIPoisson.ext (smul_add r x.idem y.idem) (smul_add r _ _)
  add_smul r s x := TypeIPoisson.ext (add_smul r s x.idem) (add_smul r s _)
  zero_smul x := TypeIPoisson.ext (zero_smul F x.idem) (zero_smul F _)

instance : NonUnitalCommRing (TypeIPoisson F hasIdem Z) where
  left_distrib a b c := TypeIPoisson.ext (mul_add a.idem b.idem c.idem) (add_zero 0).symm
  right_distrib a b c := TypeIPoisson.ext (add_mul a.idem b.idem c.idem) (add_zero 0).symm
  zero_mul a := TypeIPoisson.ext (zero_mul a.idem) rfl
  mul_zero a := TypeIPoisson.ext (mul_zero a.idem) rfl
  mul_assoc a b c := TypeIPoisson.ext (mul_assoc a.idem b.idem c.idem) rfl
  mul_comm a b := TypeIPoisson.ext (mul_comm a.idem b.idem) rfl

instance : IsScalarTower F (TypeIPoisson F hasIdem Z) (TypeIPoisson F hasIdem Z) where
  smul_assoc r x y := TypeIPoisson.ext (smul_mul_assoc r x.idem y.idem) (smul_zero r).symm

instance : SMulCommClass F (TypeIPoisson F hasIdem Z) (TypeIPoisson F hasIdem Z) where
  smul_comm r x y := TypeIPoisson.ext (mul_smul_comm r x.idem y.idem).symm (smul_zero r)

end AlgInstances

/-- Every `TypeIPoisson F hasIdem Z` with zero bracket satisfies `IsCanonicalTypeI`. -/
theorem isCanonicalTypeI (F : Type*) [Field F] (hasIdem : Bool) (Z : Type*)
    [AddCommGroup Z] [Module F Z] :
    IsCanonicalTypeI F (TypeIPoisson F hasIdem Z) 0 := by
  let E : Submodule F (TypeIPoisson F hasIdem Z) :=
    { carrier := {x | x.zeroPart = 0}
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, add_zeroPart] at *
        simp [ha, hb]
      zero_mem' := rfl
      smul_mem' := fun r {x} hx ↦ by
        simp only [Set.mem_ofPred_eq, smul_zeroPart] at *; simp [hx] }
  let Zsub : Submodule F (TypeIPoisson F hasIdem Z) :=
    { carrier := {x | x.idem = 0}
      add_mem' := fun {a b} ha hb ↦ by simp only [Set.mem_ofPred_eq, add_idem] at *; simp [ha, hb]
      zero_mem' := rfl
      smul_mem' := fun r {x} hx ↦ by
        simp only [Set.mem_ofPred_eq, smul_idem] at *; simp [hx] }
  refine ⟨E, Zsub, ?_, ?_, ?_, fun _ _ ↦ rfl⟩
  · rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      intro x hx
      rcases Submodule.mem_inf.mp hx with ⟨hxE, hxZ⟩
      rw [Submodule.mem_bot]
      exact TypeIPoisson.ext hxZ hxE
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx_eq : x = ⟨x.idem, 0⟩ + ⟨0, x.zeroPart⟩ :=
        TypeIPoisson.ext (add_zero _).symm (zero_add _).symm
      rw [hx_eq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (by change (0 : Z) = 0; rfl))
        (Submodule.mem_sup_right (by change (0 : Fin (if hasIdem then 1 else 0) → F) = 0; rfl))
  · cases hasIdem
    · left
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      exact TypeIPoisson.ext (funext fun i ↦ Fin.elim0 i) hx
    · right
      let e : TypeIPoisson F true Z := ⟨fun _ ↦ 1, 0⟩
      refine ⟨e, ?_, ?_, ?_, ?_⟩
      · intro h
        have h0 := congrFun (congrArg TypeIPoisson.idem h) ⟨0, by simp⟩
        exact one_ne_zero h0
      · exact TypeIPoisson.ext (funext fun _ ↦ mul_one 1) rfl
      · refine le_antisymm ?_ ?_
        · intro x hx
          refine Submodule.mem_span_singleton.mpr ⟨x.idem ⟨0, by simp⟩, ?_⟩
          refine TypeIPoisson.ext (funext fun i ↦ ?_) ?_
          · obtain ⟨j, hj⟩ := i
            simp only [↓reduceIte] at hj
            have hj0 : j = 0 := by omega
            subst hj0
            simp [e]
          · simpa [e] using hx.symm
        · rw [Submodule.span_le, Set.singleton_subset_iff]
          rfl
      · intro z hz
        exact TypeIPoisson.ext (funext fun i ↦ by simp [e, congrFun hz i]) rfl
  · intro z₁ hz₁ z₂ hz₂
    exact TypeIPoisson.ext (funext fun i ↦ by simp [congrFun hz₁ i]) rfl

end TypeIPoisson

/-- Concrete vector space underlying canonical Type (II) algebras
`E ⊕ Z ⊕ V ⊕ F c` (`hasIdem = true` for `E = F e`, `false` for `E = 0`). -/
@[ext]
structure TypeIISpace (F : Type*) (hasIdem : Bool) (Z V : Type*) where
  /-- Idempotent coordinate (`Fin 1 → F` when `hasIdem = true`, `Fin 0 → F` when `false`). -/
  idem : Fin (if hasIdem then 1 else 0) → F
  /-- Associative-zero, Lie-central summand `Z`. -/
  zeroPart : Z
  /-- Active component `V` carrying the forms `β` and `ω`. -/
  activePart : V
  /-- Coordinate along the one-dimensional central square line `F c`. -/
  squareCoeff : F

namespace TypeIISpace

section Instances

variable {F : Type*} {hasIdem : Bool} {Z V : Type*}

instance [Zero F] [Zero Z] [Zero V] : Zero (TypeIISpace F hasIdem Z V) := ⟨⟨0, 0, 0, 0⟩⟩
instance [Add F] [Add Z] [Add V] : Add (TypeIISpace F hasIdem Z V) :=
  ⟨fun x y ↦ ⟨x.idem + y.idem, x.zeroPart + y.zeroPart, x.activePart + y.activePart,
    x.squareCoeff + y.squareCoeff⟩⟩
instance [Neg F] [Neg Z] [Neg V] : Neg (TypeIISpace F hasIdem Z V) :=
  ⟨fun x ↦ ⟨-x.idem, -x.zeroPart, -x.activePart, -x.squareCoeff⟩⟩
instance [Sub F] [Sub Z] [Sub V] : Sub (TypeIISpace F hasIdem Z V) :=
  ⟨fun x y ↦ ⟨x.idem - y.idem, x.zeroPart - y.zeroPart, x.activePart - y.activePart,
    x.squareCoeff - y.squareCoeff⟩⟩
instance [SMul ℕ F] [SMul ℕ Z] [SMul ℕ V] : SMul ℕ (TypeIISpace F hasIdem Z V) :=
  ⟨fun n x ↦ ⟨n • x.idem, n • x.zeroPart, n • x.activePart, n • x.squareCoeff⟩⟩
instance [SMul ℤ F] [SMul ℤ Z] [SMul ℤ V] : SMul ℤ (TypeIISpace F hasIdem Z V) :=
  ⟨fun n x ↦ ⟨n • x.idem, n • x.zeroPart, n • x.activePart, n • x.squareCoeff⟩⟩
instance [Mul F] [SMul F Z] [SMul F V] : SMul F (TypeIISpace F hasIdem Z V) :=
  ⟨fun r x ↦ ⟨r • x.idem, r • x.zeroPart, r • x.activePart, r • x.squareCoeff⟩⟩

@[simp] lemma zero_idem [Zero F] [Zero Z] [Zero V] :
    (0 : TypeIISpace F hasIdem Z V).idem = 0 := rfl
@[simp] lemma zero_zeroPart [Zero F] [Zero Z] [Zero V] :
    (0 : TypeIISpace F hasIdem Z V).zeroPart = 0 := rfl
@[simp] lemma zero_activePart [Zero F] [Zero Z] [Zero V] :
    (0 : TypeIISpace F hasIdem Z V).activePart = 0 := rfl
@[simp] lemma zero_squareCoeff [Zero F] [Zero Z] [Zero V] :
    (0 : TypeIISpace F hasIdem Z V).squareCoeff = 0 := rfl
@[simp] lemma add_idem [Add F] [Add Z] [Add V] (x y : TypeIISpace F hasIdem Z V) :
    (x + y).idem = x.idem + y.idem := rfl
@[simp] lemma add_zeroPart [Add F] [Add Z] [Add V] (x y : TypeIISpace F hasIdem Z V) :
    (x + y).zeroPart = x.zeroPart + y.zeroPart := rfl
@[simp] lemma add_activePart [Add F] [Add Z] [Add V] (x y : TypeIISpace F hasIdem Z V) :
    (x + y).activePart = x.activePart + y.activePart := rfl
@[simp] lemma add_squareCoeff [Add F] [Add Z] [Add V] (x y : TypeIISpace F hasIdem Z V) :
    (x + y).squareCoeff = x.squareCoeff + y.squareCoeff := rfl
@[simp] lemma neg_idem [Neg F] [Neg Z] [Neg V] (x : TypeIISpace F hasIdem Z V) :
    (-x).idem = -x.idem := rfl
@[simp] lemma neg_zeroPart [Neg F] [Neg Z] [Neg V] (x : TypeIISpace F hasIdem Z V) :
    (-x).zeroPart = -x.zeroPart := rfl
@[simp] lemma neg_activePart [Neg F] [Neg Z] [Neg V] (x : TypeIISpace F hasIdem Z V) :
    (-x).activePart = -x.activePart := rfl
@[simp] lemma neg_squareCoeff [Neg F] [Neg Z] [Neg V] (x : TypeIISpace F hasIdem Z V) :
    (-x).squareCoeff = -x.squareCoeff := rfl
@[simp] lemma sub_idem [Sub F] [Sub Z] [Sub V] (x y : TypeIISpace F hasIdem Z V) :
    (x - y).idem = x.idem - y.idem := rfl
@[simp] lemma sub_zeroPart [Sub F] [Sub Z] [Sub V] (x y : TypeIISpace F hasIdem Z V) :
    (x - y).zeroPart = x.zeroPart - y.zeroPart := rfl
@[simp] lemma sub_activePart [Sub F] [Sub Z] [Sub V] (x y : TypeIISpace F hasIdem Z V) :
    (x - y).activePart = x.activePart - y.activePart := rfl
@[simp] lemma sub_squareCoeff [Sub F] [Sub Z] [Sub V] (x y : TypeIISpace F hasIdem Z V) :
    (x - y).squareCoeff = x.squareCoeff - y.squareCoeff := rfl
@[simp] lemma nsmul_idem [SMul ℕ F] [SMul ℕ Z] [SMul ℕ V]
    (n : ℕ) (x : TypeIISpace F hasIdem Z V) : (n • x).idem = n • x.idem := rfl
@[simp] lemma nsmul_zeroPart [SMul ℕ F] [SMul ℕ Z] [SMul ℕ V]
    (n : ℕ) (x : TypeIISpace F hasIdem Z V) : (n • x).zeroPart = n • x.zeroPart := rfl
@[simp] lemma nsmul_activePart [SMul ℕ F] [SMul ℕ Z] [SMul ℕ V]
    (n : ℕ) (x : TypeIISpace F hasIdem Z V) : (n • x).activePart = n • x.activePart := rfl
@[simp] lemma nsmul_squareCoeff [SMul ℕ F] [SMul ℕ Z] [SMul ℕ V]
    (n : ℕ) (x : TypeIISpace F hasIdem Z V) : (n • x).squareCoeff = n • x.squareCoeff := rfl
@[simp] lemma zsmul_idem [SMul ℤ F] [SMul ℤ Z] [SMul ℤ V]
    (n : ℤ) (x : TypeIISpace F hasIdem Z V) : (n • x).idem = n • x.idem := rfl
@[simp] lemma zsmul_zeroPart [SMul ℤ F] [SMul ℤ Z] [SMul ℤ V]
    (n : ℤ) (x : TypeIISpace F hasIdem Z V) : (n • x).zeroPart = n • x.zeroPart := rfl
@[simp] lemma zsmul_activePart [SMul ℤ F] [SMul ℤ Z] [SMul ℤ V]
    (n : ℤ) (x : TypeIISpace F hasIdem Z V) : (n • x).activePart = n • x.activePart := rfl
@[simp] lemma zsmul_squareCoeff [SMul ℤ F] [SMul ℤ Z] [SMul ℤ V]
    (n : ℤ) (x : TypeIISpace F hasIdem Z V) : (n • x).squareCoeff = n • x.squareCoeff := rfl
@[simp] lemma smul_idem [Mul F] [SMul F Z] [SMul F V] (r : F) (x : TypeIISpace F hasIdem Z V) :
    (r • x).idem = r • x.idem := rfl
@[simp] lemma smul_zeroPart [Mul F] [SMul F Z] [SMul F V]
    (r : F) (x : TypeIISpace F hasIdem Z V) : (r • x).zeroPart = r • x.zeroPart := rfl
@[simp] lemma smul_activePart [Mul F] [SMul F Z] [SMul F V]
    (r : F) (x : TypeIISpace F hasIdem Z V) : (r • x).activePart = r • x.activePart := rfl
@[simp] lemma smul_squareCoeff [Mul F] [SMul F Z] [SMul F V]
    (r : F) (x : TypeIISpace F hasIdem Z V) : (r • x).squareCoeff = r • x.squareCoeff := rfl

end Instances

section ModuleInstances

variable {F : Type*} [Field F] {hasIdem : Bool} {Z V : Type*}
  [AddCommGroup Z] [Module F Z] [AddCommGroup V] [Module F V]

instance instAddCommGroup : AddCommGroup (TypeIISpace F hasIdem Z V) where
  add_assoc a b c := TypeIISpace.ext (add_assoc a.idem b.idem c.idem)
    (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := TypeIISpace.ext (zero_add a.idem) (zero_add _) (zero_add _) (zero_add _)
  add_zero a := TypeIISpace.ext (add_zero a.idem) (add_zero _) (add_zero _) (add_zero _)
  nsmul := (· • ·)
  nsmul_zero x := TypeIISpace.ext (zero_smul ℕ x.idem)
    (zero_smul ℕ _) (zero_smul ℕ _) (zero_smul ℕ _)
  nsmul_succ n x := TypeIISpace.ext (succ_nsmul x.idem n)
    (succ_nsmul _ n) (succ_nsmul _ n) (succ_nsmul _ n)
  zsmul := (· • ·)
  zsmul_zero' x := TypeIISpace.ext (zero_smul ℤ x.idem)
    (zero_smul ℤ _) (zero_smul ℤ _) (zero_smul ℤ _)
  zsmul_succ' n x := TypeIISpace.ext (SubNegMonoid.zsmul_succ' n x.idem)
    (SubNegMonoid.zsmul_succ' n x.zeroPart) (SubNegMonoid.zsmul_succ' n x.activePart)
    (SubNegMonoid.zsmul_succ' n x.squareCoeff)
  zsmul_neg' n x := TypeIISpace.ext (SubNegMonoid.zsmul_neg' n x.idem)
    (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel a := TypeIISpace.ext (neg_add_cancel a.idem)
    (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := TypeIISpace.ext (add_comm a.idem b.idem)
    (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := TypeIISpace.ext (sub_eq_add_neg a.idem b.idem)
    (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance instModule : Module F (TypeIISpace F hasIdem Z V) where
  one_smul x := TypeIISpace.ext (one_smul F x.idem) (one_smul F _) (one_smul F _) (one_smul F _)
  mul_smul r s x := TypeIISpace.ext (mul_smul r s x.idem)
    (mul_smul r s _) (mul_smul r s _) (mul_smul r s _)
  smul_zero r := TypeIISpace.ext (smul_zero r) (smul_zero r) (smul_zero r) (smul_zero r)
  smul_add r x y := TypeIISpace.ext (smul_add r x.idem y.idem)
    (smul_add r _ _) (smul_add r _ _) (smul_add r _ _)
  add_smul r s x := TypeIISpace.ext (add_smul r s x.idem)
    (add_smul r s _) (add_smul r s _) (add_smul r s _)
  zero_smul x := TypeIISpace.ext (zero_smul F x.idem)
    (zero_smul F _) (zero_smul F _) (zero_smul F _)

end ModuleInstances

end TypeIISpace

section TypeIIOps

variable (F : Type*) [Field F] (hasIdem : Bool) (Z V : Type*)
  [AddCommGroup Z] [Module F Z] [AddCommGroup V] [Module F V]

/-- Associative multiplication on `TypeIISpace F hasIdem Z V` induced by a symmetric bilinear
form `β : BilinForm F V`: `(a₁, z₁, v₁, γ₁) * (a₂, z₂, v₂, γ₂) = (a₁ * a₂, 0, 0, β v₁ v₂)`. -/
@[instance_reducible]
def typeIIMul (β : LinearMap.BilinForm F V) (hβ : β.IsSymm) :
    NonUnitalCommRing (TypeIISpace F hasIdem Z V) where
  toAddCommGroup := TypeIISpace.instAddCommGroup
  mul x y := ⟨x.idem * y.idem, 0, 0, β x.activePart y.activePart⟩
  left_distrib a b c := TypeIISpace.ext (mul_add a.idem b.idem c.idem) (add_zero 0).symm
    (add_zero 0).symm (map_add (β a.activePart) b.activePart c.activePart)
  right_distrib a b c := TypeIISpace.ext (add_mul a.idem b.idem c.idem) (add_zero 0).symm
    (add_zero 0).symm (LinearMap.BilinForm.add_left a.activePart b.activePart c.activePart)
  zero_mul a := TypeIISpace.ext (zero_mul a.idem) rfl rfl (LinearMap.BilinForm.zero_left _)
  mul_zero a := TypeIISpace.ext (mul_zero a.idem) rfl rfl (LinearMap.BilinForm.zero_right _)
  mul_assoc a b c := TypeIISpace.ext (mul_assoc a.idem b.idem c.idem) rfl rfl
    ((LinearMap.BilinForm.zero_left c.activePart).trans
      (LinearMap.BilinForm.zero_right a.activePart).symm)
  mul_comm a b := TypeIISpace.ext (mul_comm a.idem b.idem) rfl rfl
    (hβ.eq a.activePart b.activePart)

/-- `typeIIMul` makes `TypeIISpace F hasIdem Z V` satisfy `IsScalarTower F P P`. -/
lemma typeIIMul_isScalarTower (β : LinearMap.BilinForm F V) (hβ : β.IsSymm) :
    let _ : NonUnitalCommRing (TypeIISpace F hasIdem Z V) := typeIIMul F hasIdem Z V β hβ
    IsScalarTower F (TypeIISpace F hasIdem Z V) (TypeIISpace F hasIdem Z V) := by
  let : NonUnitalCommRing (TypeIISpace F hasIdem Z V) := typeIIMul F hasIdem Z V β hβ
  refine ⟨fun r x y ↦ ?_⟩
  exact TypeIISpace.ext (smul_mul_assoc r x.idem y.idem) (smul_zero r).symm (smul_zero r).symm
    (LinearMap.BilinForm.smul_left r x.activePart y.activePart)

/-- `typeIIMul` makes `TypeIISpace F hasIdem Z V` satisfy `SMulCommClass F P P`. -/
lemma typeIIMul_smulCommClass (β : LinearMap.BilinForm F V) (hβ : β.IsSymm) :
    let _ : NonUnitalCommRing (TypeIISpace F hasIdem Z V) := typeIIMul F hasIdem Z V β hβ
    SMulCommClass F (TypeIISpace F hasIdem Z V) (TypeIISpace F hasIdem Z V) := by
  let : NonUnitalCommRing (TypeIISpace F hasIdem Z V) := typeIIMul F hasIdem Z V β hβ
  refine ⟨fun r x y ↦ ?_⟩
  exact TypeIISpace.ext (mul_smul_comm r x.idem y.idem).symm (smul_zero r) (smul_zero r)
    (LinearMap.BilinForm.smul_right r x.activePart y.activePart).symm

omit [Module F Z] in
/-- Definitional multiplication formula for `typeIIMul`. -/
theorem typeIIMul_mul_def (β : LinearMap.BilinForm F V) (hβ : β.IsSymm)
    (x y : TypeIISpace F hasIdem Z V) :
    let _ : NonUnitalCommRing (TypeIISpace F hasIdem Z V) := typeIIMul F hasIdem Z V β hβ
    x * y = ⟨x.idem * y.idem, 0, 0, β x.activePart y.activePart⟩ := rfl

omit [Module F Z] in
@[simp] lemma typeIIMul_mul_idem (β : LinearMap.BilinForm F V) (hβ : β.IsSymm)
    (x y : TypeIISpace F hasIdem Z V) :
    let _ : NonUnitalCommRing (TypeIISpace F hasIdem Z V) := typeIIMul F hasIdem Z V β hβ
    (x * y).idem = x.idem * y.idem := rfl

omit [Module F Z] in
@[simp] lemma typeIIMul_mul_zeroPart (β : LinearMap.BilinForm F V) (hβ : β.IsSymm)
    (x y : TypeIISpace F hasIdem Z V) :
    let _ : NonUnitalCommRing (TypeIISpace F hasIdem Z V) := typeIIMul F hasIdem Z V β hβ
    (x * y).zeroPart = 0 := rfl

omit [Module F Z] in
@[simp] lemma typeIIMul_mul_activePart (β : LinearMap.BilinForm F V) (hβ : β.IsSymm)
    (x y : TypeIISpace F hasIdem Z V) :
    let _ : NonUnitalCommRing (TypeIISpace F hasIdem Z V) := typeIIMul F hasIdem Z V β hβ
    (x * y).activePart = 0 := rfl

omit [Module F Z] in
@[simp] lemma typeIIMul_mul_squareCoeff (β : LinearMap.BilinForm F V) (hβ : β.IsSymm)
    (x y : TypeIISpace F hasIdem Z V) :
    let _ : NonUnitalCommRing (TypeIISpace F hasIdem Z V) := typeIIMul F hasIdem Z V β hβ
    (x * y).squareCoeff = β x.activePart y.activePart := rfl

/-- Bilinear Poisson bracket on `TypeIISpace F hasIdem Z V` induced by `ω : BilinForm F V`:
`[(a₁, z₁, v₁, γ₁), (a₂, z₂, v₂, γ₂)] = (0, 0, 0, ω v₁ v₂)`. -/
def typeIIBracket (ω : LinearMap.BilinForm F V) :
    TypeIISpace F hasIdem Z V →ₗ[F]
      TypeIISpace F hasIdem Z V →ₗ[F] TypeIISpace F hasIdem Z V where
  toFun x :=
    { toFun := fun y ↦ ⟨0, 0, 0, ω x.activePart y.activePart⟩
      map_add' := fun y₁ y₂ ↦ TypeIISpace.ext (add_zero 0).symm (add_zero 0).symm
        (add_zero 0).symm (map_add (ω x.activePart) y₁.activePart y₂.activePart)
      map_smul' := fun r y ↦ TypeIISpace.ext (smul_zero r).symm (smul_zero r).symm
        (smul_zero r).symm (map_smul (ω x.activePart) r y.activePart) }
  map_add' x₁ x₂ := by
    ext y
    · exact (add_zero 0).symm
    · exact (add_zero 0).symm
    · exact (add_zero 0).symm
    · simp [map_add]
  map_smul' r x := by
    ext y
    · exact (smul_zero r).symm
    · exact (smul_zero r).symm
    · exact (smul_zero r).symm
    · simp

/-- Definitional bracket evaluation formula for `typeIIBracket`. -/
theorem typeIIBracket_def (ω : LinearMap.BilinForm F V) (x y : TypeIISpace F hasIdem Z V) :
    typeIIBracket F hasIdem Z V ω x y = ⟨0, 0, 0, ω x.activePart y.activePart⟩ := rfl

@[simp]
lemma typeIIBracket_apply (ω : LinearMap.BilinForm F V) (x y : TypeIISpace F hasIdem Z V) :
    typeIIBracket F hasIdem Z V ω x y = ⟨0, 0, 0, ω x.activePart y.activePart⟩ := rfl

/-- **No hidden compatibility**: for *any* symmetric bilinear form `β` and *any* alternating
bilinear form `ω` on `V`, `typeIIBracket` is a non-unital Poisson bracket on
`(TypeIISpace F hasIdem Z V, typeIIMul β hβ)` without any compatibility condition between `β` and
`ω`. -/
theorem rem_no_compatibility (β ω : LinearMap.BilinForm F V) (hβ : β.IsSymm) (hω : ω.IsAlt) :
    let _ : NonUnitalCommRing (TypeIISpace F hasIdem Z V) := typeIIMul F hasIdem Z V β hβ
    (typeIIBracket F hasIdem Z V ω).IsNonUnitalPoissonBracket := by
  let : NonUnitalCommRing (TypeIISpace F hasIdem Z V) := typeIIMul F hasIdem Z V β hβ
  have hmul : ∀ a b : TypeIISpace F hasIdem Z V,
      a * b = ⟨a.idem * b.idem, 0, 0, β a.activePart b.activePart⟩ := fun _ _ ↦ rfl
  refine ⟨fun x ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · exact TypeIISpace.ext rfl rfl rfl (hω.self_eq_zero x.activePart)
  · exact TypeIISpace.ext (by simp) (by simp) (by simp) (by simp)
  · refine TypeIISpace.ext ?_ ?_ ?_ ?_ <;>
    · simp only [typeIIBracket_apply, hmul]
      simp

end TypeIIOps

end ConcreteCarriers

end Papers.arxiv_2609_13767

end
