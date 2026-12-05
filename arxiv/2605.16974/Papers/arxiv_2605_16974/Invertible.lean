module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilia Pirashvili, "n-ary elliptic groups,
   rings, and primes in arithmetic progressions", arXiv:2605.16974,
   https://arxiv.org/abs/2605.16974. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16974.ClassGroup

/-!
# The Invertible Case `n + 1 ∈ Rˣ`: Kernels, Quotients, Cancellativity, and Fields

This module formalizes Section 9.1 (`n + 1 ∈ Rˣ`) of Ilia Pirashvili's preprint
`arXiv:2605.16974` (Section 9.2 on `NEll n ℤ[1/(n+1)]` is formalized in `LocalizationZ.lean`):

## Main declarations & source correspondence

- **Section 9.1 (Kernels, Congruences, and First Isomorphism Theorem)**:
  - `IsZeroElement`, `naryKernel`, `mem_naryKernel_zero` (`lem:ker_ideal`, `thm:first_iso`(i));
  - `idealCongruenceRel_naryKernel_iff` (`prop:ker_congruence`: `x ~_{ker_n(f)} y ↔ f x = f y`);
  - `firstIsoFactor`, `firstIsoFactor_injective`, `firstIso_unique`, `firstIsoEquiv`
    (`thm:first_iso`: factored morphism, injectivity, uniqueness, and `A / ker_n(f) ≃ im(f)`);
  - `naryKernel_map_eq_liftIdeal` (`prop:kernel_is_J`: `ker_n(NEll(g)) = J(ker g)`);
  - `quotientLiftIdealEquiv` (`thm:quotient_iso`: `NEll n R / J(fa) ≃ NEll n (R ⧸ fa)`).
- **Section 9.1.1 (Cancellativity, Inverses, Fields, Maximal Ideals)**:
  - `IsIdealCancellative`, `IsIdealField` (`def:ideal_cancel`, `def:ideal_field`,
    `nt:cancellative_field`);
  - `sigmaNormEquiv`, `sigmaNormMulEquiv` (`lem:norm_iso`: `Σₙ : NEll n R ≃* R`),
    `isNaryCancellative_iff_isDomain` (`cor:cancel_invertible`), `isNaryCancellative_zmod9`
    (Section 9.1.1 `ℤ/9ℤ` remark), `isNaryCancellative_iff_isIdealCancellative`;
  - `circ_inverse_formula`, `zeroElem_not_isCircUnit` (`lem:circ_inverse`);
  - `isNaryField_char_tfae` (`thm:nary_field_char`, all four equivalences (i)–(iv));
  - `isNaryMaximalIdeal_isNaryPrimeIdeal` (`thm:max_implies_prime`),
    `IsIdealField.isIdealCancellative`, `isNaryField_iff_isIdealField`.
-/

@[expose] public section

namespace Papers.arxiv_2605_16974

open NaryEllipticGroup NaryEllipticRing NEll

namespace InvertibleCase

/-- An `n`-ary elliptic ring element `z` that is `∘ₙ`-absorbing (`IsAbsorbing n z`) and
idempotent under the `n`-ary operation (`op (fun _ ↦ z) = z`), corresponding to `z_R = (n + 1)⁻¹`
in `NEll n R` when `IsUnit ((n + 1 : ℕ) : R)`. -/
def IsZeroElement (n : ℕ) {A : Type*} [NaryEllipticRing n A] (z : A) : Prop :=
  IsAbsorbing n z ∧ op (fun _ : Fin n ↦ z) = z

section AbstractKernel

variable {n : ℕ} {A B : Type*} [NaryEllipticRing n A] [NaryEllipticRing n B]

/-- The `n`-ary kernel `ker_n(f) := f⁻¹({z_B})` of an `n`-ary elliptic ring homomorphism `f`,
closed as an `n`-ary ideal whenever `zB` is a zero element of `B`. -/
def naryKernel (f : NaryEllipticRingHom n A B) (zB : B) (hzB : IsZeroElement n zB) :
    NaryEllipticIdeal n A where
  carrier := { a : A | f a = zB }
  op_mem' a ha := by
    change f (op a) = zB
    rw [f.map_op]
    have hcomp : f ∘ a = fun _ : Fin n ↦ zB := funext ha
    rw [hcomp, hzB.2]
  circ_mem' a r hr := by
    change f (NaryEllipticRing.circ n a r) = zB
    rw [f.map_circ, hr, NaryEllipticRing.circ_comm, hzB.1 (f a)]

@[simp]
theorem mem_naryKernel {f : NaryEllipticRingHom n A B} {zB : B} {hzB : IsZeroElement n zB}
    {x : A} :
    x ∈ naryKernel f zB hzB ↔ f x = zB :=
  Iff.rfl

/-- Whenever `f zA = zB`, `zA` belongs to `ker_n(f)` so the kernel ideal is nonempty. -/
theorem mem_naryKernel_zero (f : NaryEllipticRingHom n A B) {zA : A} {zB : B}
    {hzB : IsZeroElement n zB} (hfz : f zA = zB) :
    zA ∈ naryKernel f zB hzB :=
  hfz

/-- When `zA` is a basepoint with `f zA = zB` and `zB` is a zero element of `B`, the kernel
congruence satisfies `x ~_{ker_n(f)} y ↔ f x = f y`. -/
theorem idealCongruenceRel_naryKernel_iff (f : NaryEllipticRingHom n A B)
    {zA : A} {zB : B} (hzB : IsZeroElement n zB) (hfz : f zA = zB) (x y : A) :
    IdealCongruenceRel (naryKernel f zB hzB) x y ↔ f x = f y := by
  have hne : ((naryKernel f zB hzB : NaryEllipticIdeal n A) : Set A).Nonempty :=
    ⟨zA, hfz⟩
  rw [idealCongruenceRel_nonempty hne]
  have h2n : 2 ≤ n := two_le A
  constructor
  · rintro ⟨a, b, ha, hb, heq⟩
    have hf := congrArg f heq
    rw [f.map_op, f.map_op] at hf
    have hfa : f ∘ consN (one_le A) x a = consN (one_le B) (f x) (fun _ ↦ zB) := by
      ext ⟨k, hk⟩
      rcases k with _ | k
      · simp [consN_zero]
      · simp only [Function.comp_apply, consN_apply, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceDIte, Nat.add_sub_cancel]
        exact ha ⟨k, by omega⟩
    have hfb : f ∘ consN (one_le A) y b = consN (one_le B) (f y) (fun _ ↦ zB) := by
      ext ⟨k, hk⟩
      rcases k with _ | k
      · simp [consN_zero]
      · simp only [Function.comp_apply, consN_apply, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceDIte, Nat.add_sub_cancel]
        exact hb ⟨k, by omega⟩
    rw [hfa, hfb] at hf
    have hf2 := congrArg (fun t ↦ op (consN (one_le B) t (fun _ : Fin (n - 1) ↦ zB))) hf
    rwa [op_consN_op_consN, op_consN_op_consN] at hf2
  · intro hxy
    have h1n : 1 ≤ n - 1 := by omega
    let tailZ : Fin (n - 1) → A := fun _ ↦ zA
    let u : A := op (consN (one_le A) y tailZ)
    let tailUx : Fin (n - 1) → A := consN h1n u (fun _ ↦ zA)
    let tailXy : Fin (n - 1) → A := consN h1n x (fun _ ↦ zA)
    let a₀ : A := op (consN (one_le A) x tailUx)
    have ha₀_ker : a₀ ∈ naryKernel f zB hzB := by
      rw [mem_naryKernel]
      change f (op (consN (one_le A) x tailUx)) = zB
      rw [f.map_op]
      let tailB : Fin (n - 1) → B := consN h1n (f y) (fun _ ↦ zB)
      have harg : f ∘ consN (one_le A) x tailUx =
          consN (n := n) (one_le B) (f y)
            (consN (n := n - 1) h1n (op (consN (one_le B) (f y) (fun _ : Fin (n - 1) ↦ zB)))
              (fun _ ↦ zB)) := by
        ext ⟨k, hk⟩
        rcases k with _ | k
        · simp [consN_apply, hxy]
        · rcases k with _ | k
          · simp only [Function.comp_apply, consN_apply, Nat.add_eq_zero_iff, one_ne_zero,
              and_false, ↓reduceDIte, Nat.add_sub_cancel, tailUx]
            change f (op (consN (one_le A) y tailZ)) = _
            rw [f.map_op]
            congr 1
            ext ⟨j, hj⟩
            rcases j with _ | j
            · simp [consN_zero]
            · simp [consN_apply, tailZ, hfz]
          · simp [Function.comp_apply, consN_apply, tailUx, hfz]
      have hswap_outer :
          consN (n := n) (one_le B) (f y)
            (consN (n := n - 1) h1n (op (consN (one_le B) (f y) (fun _ : Fin (n - 1) ↦ zB)))
              (fun _ ↦ zB)) =
          (consN (n := n) (one_le B) (op (consN (one_le B) (f y) (fun _ : Fin (n - 1) ↦ zB)))
            tailB) ∘ Equiv.swap ⟨0, one_le B⟩ ⟨1, by omega⟩ := by
        ext ⟨j, hj⟩
        rcases j with _ | j
        · simp [consN_apply, tailB]
        · rcases j with _ | j
          · simp [consN_apply, tailB]
          · have hj0 : (⟨j + 2, hj⟩ : Fin n) ≠ ⟨0, one_le B⟩ := by
              intro h; exact absurd (congrArg Fin.val h) (by simp)
            have hj1 : (⟨j + 2, hj⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
              intro h; exact absurd (congrArg Fin.val h) (by simp)
            simp [Equiv.swap_apply_def, hj0, hj1, consN_apply, tailB]
      have hswap_inner : consN (one_le B) (f y) (fun _ ↦ zB) =
          (consN (one_le B) zB tailB) ∘ Equiv.swap ⟨0, one_le B⟩ ⟨1, by omega⟩ := by
        ext ⟨j, hj⟩
        rcases j with _ | j
        · simp [consN_apply, tailB]
        · rcases j with _ | j
          · simp [consN_apply, tailB]
          · have hj0 : (⟨j + 2, hj⟩ : Fin n) ≠ ⟨0, one_le B⟩ := by
              intro h; exact absurd (congrArg Fin.val h) (by simp)
            have hj1 : (⟨j + 2, hj⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
              intro h; exact absurd (congrArg Fin.val h) (by simp)
            simp [Equiv.swap_apply_def, hj0, hj1, consN_apply, tailB]
      rw [harg, hswap_outer, op_swap]
      have hop_in : op (consN (n := n) (one_le B) (f y) (fun _ ↦ zB)) =
          op (consN (n := n) (one_le B) zB tailB) := by
        rw [hswap_inner, op_swap]
      rw [hop_in, op_consN_op_consN]
    refine ⟨consN h1n a₀ (fun _ ↦ zA), tailZ, ?_, fun _ ↦ hfz, ?_⟩
    · intro i
      rcases i with ⟨_ | i, hi⟩
      · simpa [consN_zero] using ha₀_ker
      · simp [consN_apply, hfz]
    · have hswap1 : consN (one_le A) x (consN h1n a₀ (fun _ ↦ zA)) =
          (consN (one_le A) a₀ tailXy) ∘ Equiv.swap ⟨0, one_le A⟩ ⟨1, by omega⟩ := by
        ext ⟨j, hj⟩
        rcases j with _ | j
        · simp [consN_apply, tailXy]
        · rcases j with _ | j
          · simp [consN_apply, tailXy]
          · have hj0 : (⟨j + 2, hj⟩ : Fin n) ≠ ⟨0, one_le A⟩ := by
              intro h; exact absurd (congrArg Fin.val h) (by simp)
            have hj1 : (⟨j + 2, hj⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
              intro h; exact absurd (congrArg Fin.val h) (by simp)
            simp [Equiv.swap_apply_def, hj0, hj1, consN_apply, tailXy]
      have hswap2 : consN (one_le A) x tailUx =
          (consN (one_le A) u tailXy) ∘ Equiv.swap ⟨0, one_le A⟩ ⟨1, by omega⟩ := by
        ext ⟨j, hj⟩
        rcases j with _ | j
        · simp [consN_apply, tailUx, tailXy]
        · rcases j with _ | j
          · simp [consN_apply, tailUx, tailXy]
          · have hj0 : (⟨j + 2, hj⟩ : Fin n) ≠ ⟨0, one_le A⟩ := by
              intro h; exact absurd (congrArg Fin.val h) (by simp)
            have hj1 : (⟨j + 2, hj⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
              intro h; exact absurd (congrArg Fin.val h) (by simp)
            simp [Equiv.swap_apply_def, hj0, hj1, consN_apply, tailUx, tailXy]
      rw [hswap1, op_swap]
      change op (consN (one_le A) a₀ tailXy) = u
      have ha₀_eq : a₀ = op (consN (one_le A) u tailXy) := by
        change op (consN (one_le A) x tailUx) = _
        rw [hswap2, op_swap]
      rw [ha₀_eq, op_consN_op_consN]

/-- The image `Set.range f` as an `n`-ary elliptic subring of `B`. -/
@[instance_reducible]
def rangeSubring (f : NaryEllipticRingHom n A B) : NaryEllipticRing n (Set.range f) where
  op a := ⟨op (fun i ↦ (a i).1),
    ⟨op (fun i ↦ Classical.choose (a i).2),
      by rw [f.map_op]; congr 1; ext i; exact Classical.choose_spec (a i).2⟩⟩
  two_le := two_le B
  eg1 σ a := Subtype.ext (eg1 σ (fun i ↦ (a i).1))
  eg2 a s := Subtype.ext (by
    have hcomp : (fun i : Fin n ↦ (consN (one_le B) (⟨op fun i ↦ (consN (one_le B) s a i).1,
        ⟨op fun i ↦ Classical.choose (consN (one_le B) s a i).2, by
          rw [f.map_op]; congr 1; ext i; exact Classical.choose_spec (consN (one_le B) s a i).2⟩⟩ :
        Set.range f) a i).1) = consN (one_le B) (op fun i ↦ (consN (one_le B) s a i).1)
          (fun i ↦ (a i).1) := comp_consN Subtype.val (one_le B) _ a
    change op (fun i ↦ (consN (one_le B) _ a i).1) = s.1
    rw [hcomp]
    have hcomp2 : (fun i ↦ (consN (one_le B) s a i).1) =
        consN (one_le B) s.1 (fun i ↦ (a i).1) := comp_consN Subtype.val (one_le B) s a
    rw [hcomp2, op_consN_op_consN])
  eg3 x y w z := Subtype.ext (by
    have hs1 : ∀ (u : Fin (n - 1) → Set.range f) (t : Set.range f),
        (fun i ↦ (snocN (one_le B) u t i).1) =
          snocN (one_le B) (fun i ↦ (u i).1) t.1 :=
      fun u t ↦ comp_snocN Subtype.val (one_le B) u t
    have hc1 : ∀ (t : Set.range f) (u : Fin (n - 1) → Set.range f),
        (fun i ↦ (consN (one_le B) t u i).1) =
          consN (one_le B) t.1 (fun i ↦ (u i).1) :=
      fun t u ↦ comp_consN Subtype.val (one_le B) t u
    change op (fun i ↦ _) = op (fun i ↦ _)
    simp only [hs1, hc1]
    exact eg3 (fun i ↦ (x i).1) (fun i ↦ (y i).1) (fun i ↦ (w i).1) z.1)
  circ x y := ⟨NaryEllipticRing.circ n x.1 y.1,
    ⟨NaryEllipticRing.circ n (Classical.choose x.2) (Classical.choose y.2), by
      rw [f.map_circ, Classical.choose_spec x.2, Classical.choose_spec y.2]⟩⟩
  one := ⟨NaryEllipticRing.one n, ⟨NaryEllipticRing.one n, f.map_one⟩⟩
  circ_assoc a b c := Subtype.ext (circ_assoc a.1 b.1 c.1)
  one_circ a := Subtype.ext (one_circ a.1)
  circ_comm a b := Subtype.ext (circ_comm a.1 b.1)
  distrib_right a b := Subtype.ext (distrib_right (fun i ↦ (a i).1) b.1)

/-- The canonical factored morphism `QuotientRing (naryKernel f zB hzB) → B` induced by `f`. -/
noncomputable def firstIsoFactor (f : NaryEllipticRingHom n A B)
    {zA : A} {zB : B} (hzB : IsZeroElement n zB) (hfz : f zA = zB) :
    NaryEllipticRingHom n (QuotientRing (naryKernel f zB hzB)) B :=
  let I := naryKernel f zB hzB
  { toFun := Quotient.lift f fun x y hxy ↦
      (idealCongruenceRel_naryKernel_iff f hzB hfz x y).mp hxy
    map_op' := fun a ↦ by
      let fa : Fin n → A := fun i ↦ Quotient.out (a i)
      have ha : a = QuotientRing.mk I ∘ fa := funext fun i ↦ (Quotient.out_eq (a i)).symm
      rw [ha]
      change Quotient.lift f _ (QuotientRing.qOp I (QuotientRing.mk I ∘ fa)) =
        op (Quotient.lift f _ ∘ QuotientRing.mk I ∘ fa)
      rw [QuotientRing.qOp_comp_mk]
      exact f.map_op fa
    map_one' := f.map_one
    map_circ' := fun q₁ q₂ ↦ by
      induction q₁ using QuotientRing.ind with | _ x =>
      induction q₂ using QuotientRing.ind with | _ y =>
      exact f.map_circ x y }

@[simp]
theorem firstIsoFactor_mk (f : NaryEllipticRingHom n A B)
    {zA : A} {zB : B} (hzB : IsZeroElement n zB) (hfz : f zA = zB) (x : A) :
    firstIsoFactor f hzB hfz (QuotientRing.mk (naryKernel f zB hzB) x) = f x :=
  rfl

theorem firstIsoFactor_injective (f : NaryEllipticRingHom n A B)
    {zA : A} {zB : B} (hzB : IsZeroElement n zB) (hfz : f zA = zB) :
    Function.Injective (firstIsoFactor f hzB hfz) := by
  intro q₁ q₂ hq
  induction q₁ using QuotientRing.ind with | _ x =>
  induction q₂ using QuotientRing.ind with | _ y =>
  apply QuotientRing.sound
  exact (idealCongruenceRel_naryKernel_iff f hzB hfz x y).mpr hq

/-- First Isomorphism Theorem for `n`-ary elliptic rings: given `f : A → B` with `f zA = zB`
where `zB` is a zero element of `B`, `QuotientRing (naryKernel f zB hzB) ≃ Set.range f` as
`n`-ary elliptic rings. -/
noncomputable def firstIsoEquiv (f : NaryEllipticRingHom n A B)
    {zA : A} {zB : B} (hzB : IsZeroElement n zB) (hfz : f zA = zB) :
    let _ := rangeSubring f
    NaryEllipticRingEquiv n (QuotientRing (naryKernel f zB hzB)) (Set.range f) :=
  let _ := rangeSubring f
  let I := naryKernel f zB hzB
  let toFun : QuotientRing I → Set.range f :=
    Quotient.lift (fun x ↦ ⟨f x, x, rfl⟩) fun x y hxy ↦
      Subtype.ext ((idealCongruenceRel_naryKernel_iff f hzB hfz x y).mp hxy)
  have hbij : Function.Bijective toFun := by
    constructor
    · intro q₁ q₂ hq
      induction q₁ using QuotientRing.ind with | _ x =>
      induction q₂ using QuotientRing.ind with | _ y =>
      apply QuotientRing.sound
      rw [idealCongruenceRel_naryKernel_iff f hzB hfz]
      exact congrArg Subtype.val hq
    · rintro ⟨_, x, rfl⟩
      exact ⟨QuotientRing.mk I x, rfl⟩
  let eqv := Equiv.ofBijective toFun hbij
  { toEquiv := eqv
    map_op' := fun a ↦ by
      let fa : Fin n → A := fun i ↦ Quotient.out (a i)
      have ha : a = QuotientRing.mk I ∘ fa := funext fun i ↦ (Quotient.out_eq (a i)).symm
      rw [ha]
      change eqv (QuotientRing.qOp I (QuotientRing.mk I ∘ fa)) =
        op (eqv ∘ QuotientRing.mk I ∘ fa)
      rw [QuotientRing.qOp_comp_mk]
      apply Subtype.ext
      change f (op fa) = op fun i ↦ (eqv (QuotientRing.mk I (fa i))).1
      rw [f.map_op]
      rfl
    map_one' := Subtype.ext f.map_one
    map_circ' := fun q₁ q₂ ↦ by
      induction q₁ using QuotientRing.ind with | _ x =>
      induction q₂ using QuotientRing.ind with | _ y =>
      apply Subtype.ext
      exact f.map_circ x y }

theorem firstIsoEquiv_mk (f : NaryEllipticRingHom n A B)
    {zA : A} {zB : B} (hzB : IsZeroElement n zB) (hfz : f zA = zB) (x : A) :
    (firstIsoEquiv f hzB hfz (QuotientRing.mk (naryKernel f zB hzB) x)).1 = f x :=
  rfl

theorem firstIso_unique (f : NaryEllipticRingHom n A B)
    {zB : B} (hzB : IsZeroElement n zB)
    (g₁ g₂ : NaryEllipticRingHom n (QuotientRing (naryKernel f zB hzB)) B)
    (hg₁ : ∀ x : A, g₁ (QuotientRing.mk (naryKernel f zB hzB) x) = f x)
    (hg₂ : ∀ x : A, g₂ (QuotientRing.mk (naryKernel f zB hzB) x) = f x) :
    g₁ = g₂ := by
  ext q
  induction q using QuotientRing.ind with | _ x =>
  rw [hg₁ x, hg₂ x]

end AbstractKernel

section InvertibleBaseRing

/-- When `IsUnit ((n + 1 : ℕ) : R)`, the canonical zero element `z_R := ((n + 1 : ℕ) : R)⁻¹`
in `NEll n R`. -/
noncomputable def zeroElem (n : ℕ) (R : Type*) [CommRing R] (hunit : IsUnit ((n + 1 : ℕ) : R)) :
    NEll n R :=
  ⟨(hunit.unit⁻¹ : Rˣ)⟩

private lemma unit_mul_inv_self {R : Type*} [CommRing R] {a : R} (ha : IsUnit a) :
    a * ((ha.unit⁻¹ : Rˣ) : R) = 1 :=
  ha.mul_val_inv

private lemma inv_unit_mul_self {R : Type*} [CommRing R] {a : R} (ha : IsUnit a) :
    ((ha.unit⁻¹ : Rˣ) : R) * a = 1 :=
  ha.val_inv_mul

@[simp]
theorem sigmaVal_zeroElem (n : ℕ) (R : Type*) [CommRing R] (hunit : IsUnit ((n + 1 : ℕ) : R)) :
    sigmaVal n (zeroElem n R hunit) = 0 := by
  simp only [zeroElem, sigmaVal, unit_mul_inv_self hunit, sub_self]

theorem isZeroElement_zeroElem (n : ℕ) (R : Type*) [CommRing R] [Fact (2 ≤ n)]
    (hunit : IsUnit ((n + 1 : ℕ) : R)) :
    IsZeroElement n (zeroElem n R hunit) := by
  refine ⟨?_, ?_⟩
  · exact (sigmaVal_eq_zero_iff_isAbsorbing (zeroElem n R hunit)).mp (sigmaVal_zeroElem n R hunit)
  · apply ext
    rw [val_op, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [zeroElem]
    have hmul := unit_mul_inv_self hunit
    calc
      1 - (n : R) * ((hunit.unit⁻¹ : Rˣ) : R)
        = (((n + 1 : ℕ) : R) * ((hunit.unit⁻¹ : Rˣ) : R)) -
            (n : R) * ((hunit.unit⁻¹ : Rˣ) : R) := by rw [hmul]
      _ = ((hunit.unit⁻¹ : Rˣ) : R) := by push_cast; ring

theorem map_zeroElem {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Fact (2 ≤ n)]
    (g : R →+* S) (hR : IsUnit ((n + 1 : ℕ) : R)) (hS : IsUnit ((n + 1 : ℕ) : S)) :
    NEll.map g (zeroElem n R hR) = zeroElem n S hS := by
  apply ext
  change g ((hR.unit⁻¹ : Rˣ) : R) = ((hS.unit⁻¹ : Sˣ) : S)
  have h1 : ((n + 1 : ℕ) : S) * g ((hR.unit⁻¹ : Rˣ) : R) = 1 := by
    have hmap := congrArg g (unit_mul_inv_self hR)
    rwa [map_mul, map_natCast, map_one] at hmap
  calc
    g ((hR.unit⁻¹ : Rˣ) : R) = 1 * g ((hR.unit⁻¹ : Rˣ) : R) := (one_mul _).symm
    _ = (((hS.unit⁻¹ : Sˣ) : S) * ((n + 1 : ℕ) : S)) * g ((hR.unit⁻¹ : Rˣ) : R) := by
        rw [inv_unit_mul_self hS]
    _ = ((hS.unit⁻¹ : Sˣ) : S) * (((n + 1 : ℕ) : S) * g ((hR.unit⁻¹ : Rˣ) : R)) := by rw [mul_assoc]
    _ = ((hS.unit⁻¹ : Sˣ) : S) * 1 := by rw [h1]
    _ = ((hS.unit⁻¹ : Sˣ) : S) := mul_one _

/-- For a ring homomorphism `g : R →+* S` with `n + 1 ∈ Sˣ`, `ker_n(NEll(g)) = J(ker g)`. -/
theorem naryKernel_map_eq_liftIdeal {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Fact (2 ≤ n)]
    (g : R →+* S) (hS : IsUnit ((n + 1 : ℕ) : S)) :
    naryKernel (NEll.map (n := n) g) (zeroElem n S hS) (isZeroElement_zeroElem n S hS) =
      liftIdeal n (RingHom.ker g) := by
  ext x
  change x ∈ naryKernel (NEll.map (n := n) g) (zeroElem n S hS) (isZeroElement_zeroElem n S hS) ↔
    x ∈ liftIdeal n (RingHom.ker g)
  rw [mem_naryKernel, mem_liftIdeal, RingHom.mem_ker]
  constructor
  · intro hx
    have hsig := congrArg (sigmaVal n) hx
    rw [sigmaVal_zeroElem] at hsig
    have hcomm : sigmaVal n (NEll.map (n := n) g x) = g (sigmaVal n x) := by
      change 1 - ((n + 1 : ℕ) : S) * g x.val = g (1 - ((n + 1 : ℕ) : R) * x.val)
      simp [map_sub, map_one, map_mul, map_natCast]
    rwa [← hcomm]
  · intro hx
    apply ext
    have h1 : g (1 - ((n + 1 : ℕ) : R) * x.val) = 0 := hx
    rw [map_sub, map_one, map_mul, map_natCast, sub_eq_zero] at h1
    have hmul : ((n + 1 : ℕ) : S) * g x.val = 1 := h1.symm
    change g x.val = ((hS.unit⁻¹ : Sˣ) : S)
    calc
      g x.val = 1 * g x.val := (one_mul _).symm
      _ = (((hS.unit⁻¹ : Sˣ) : S) * ((n + 1 : ℕ) : S)) * g x.val := by
          rw [inv_unit_mul_self hS]
      _ = ((hS.unit⁻¹ : Sˣ) : S) * (((n + 1 : ℕ) : S) * g x.val) := by rw [mul_assoc]
      _ = ((hS.unit⁻¹ : Sˣ) : S) * 1 := by rw [hmul]
      _ = ((hS.unit⁻¹ : Sˣ) : S) := mul_one _

/-- For any ideal `fa : Ideal R` when `n + 1 ∈ Rˣ`, `NEll n R / J(fa) ≃ NEll n (R ⧸ fa)`. -/
noncomputable def quotientLiftIdealEquiv {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    (fa : Ideal R) (hR : IsUnit ((n + 1 : ℕ) : R)) :
    NaryEllipticRingEquiv n (QuotientRing (liftIdeal n fa)) (NEll n (R ⧸ fa)) := by
  let π : R →+* R ⧸ fa := Ideal.Quotient.mk fa
  have hQ : IsUnit ((n + 1 : ℕ) : R ⧸ fa) := by simpa [map_natCast] using hR.map π
  have hker : liftIdeal n fa =
      naryKernel (NEll.map (n := n) π) (zeroElem n (R ⧸ fa) hQ)
        (isZeroElement_zeroElem n (R ⧸ fa) hQ) := by
    rw [naryKernel_map_eq_liftIdeal]
    congr 1
    exact (Ideal.mk_ker (I := fa)).symm
  have hsound : ∀ x y : NEll n R, IdealCongruenceRel (liftIdeal n fa) x y →
      NEll.map (n := n) π x = NEll.map (n := n) π y := by
    intro x y hxy
    have hxy' : IdealCongruenceRel (naryKernel (NEll.map (n := n) π) (zeroElem n (R ⧸ fa) hQ)
        (isZeroElement_zeroElem n (R ⧸ fa) hQ)) x y := by
      simpa [hker] using hxy
    exact (idealCongruenceRel_naryKernel_iff (NEll.map (n := n) π)
      (isZeroElement_zeroElem n (R ⧸ fa) hQ) (map_zeroElem π hR hQ) x y).mp hxy'
  refine
    { toFun := Quotient.lift (NEll.map (n := n) π) hsound
      invFun := fun q ↦ QuotientRing.mk (liftIdeal n fa)
        ⟨Classical.choose (Ideal.Quotient.mk_surjective q.val)⟩
      left_inv := ?_
      right_inv := ?_
      map_op' := ?_
      map_one' := ?_
      map_circ' := ?_ }
  · intro q
    induction q using QuotientRing.ind with | _ x =>
    apply QuotientRing.sound
    have hxy_ker : IdealCongruenceRel (naryKernel (NEll.map (n := n) π) (zeroElem n (R ⧸ fa) hQ)
        (isZeroElement_zeroElem n (R ⧸ fa) hQ))
        ⟨Classical.choose (Ideal.Quotient.mk_surjective ((NEll.map (n := n) π x).val))⟩ x := by
      rw [idealCongruenceRel_naryKernel_iff (NEll.map (n := n) π)
        (isZeroElement_zeroElem n (R ⧸ fa) hQ) (map_zeroElem π hR hQ)]
      apply ext
      exact Classical.choose_spec (Ideal.Quotient.mk_surjective ((NEll.map (n := n) π x).val))
    exact Eq.mp (congrArg (fun I ↦ IdealCongruenceRel I _ x) hker.symm) hxy_ker
  · intro q
    apply ext
    exact Classical.choose_spec (Ideal.Quotient.mk_surjective q.val)
  · intro a
    let fa' : Fin n → NEll n R := fun i ↦ Quotient.out (a i)
    have ha' : a = QuotientRing.mk (liftIdeal n fa) ∘ fa' :=
      funext fun i ↦ (Quotient.out_eq (a i)).symm
    rw [ha']
    change Quotient.lift (NEll.map (n := n) π) hsound
        (QuotientRing.qOp (liftIdeal n fa) (QuotientRing.mk (liftIdeal n fa) ∘ fa')) =
      op (Quotient.lift (NEll.map (n := n) π) hsound ∘ QuotientRing.mk (liftIdeal n fa) ∘ fa')
    rw [QuotientRing.qOp_comp_mk]
    change NEll.map (n := n) π (op fa') =
      op (fun i ↦ Quotient.lift (NEll.map (n := n) π) hsound (QuotientRing.mk _ (fa' i)))
    rw [(NEll.map (n := n) π).map_op]
    rfl
  · rfl
  · intro a b
    induction a using QuotientRing.ind with | _ x =>
    induction b using QuotientRing.ind with | _ y =>
    exact (NEll.map (n := n) π).map_circ x y

/-! ### Monoid Isomorphism `Σₙ`, Cancellativity, Inverses, and `n`-ary Fields -/

/-- When `IsUnit ((n + 1 : ℕ) : R)`, `Σₙ : NEll n R ≃ R` is a monoid isomorphism from
`(NEll n R, ∘ₙ, one n)` onto `(R, *, 1)`. -/
noncomputable def sigmaNormEquiv (n : ℕ) (R : Type*) [CommRing R]
    (hR : IsUnit ((n + 1 : ℕ) : R)) :
    NEll n R ≃ R where
  toFun := sigmaVal n
  invFun q := ⟨(1 - q) * ((hR.unit⁻¹ : Rˣ) : R)⟩
  left_inv x := by
    apply ext
    simp only [sigmaVal]
    calc
      (1 - (1 - ((n + 1 : ℕ) : R) * x.val)) * ((hR.unit⁻¹ : Rˣ) : R)
        = x.val * (((hR.unit⁻¹ : Rˣ) : R) * ((n + 1 : ℕ) : R)) := by ring
      _ = x.val * 1 := by rw [inv_unit_mul_self hR]
      _ = x.val := mul_one _
  right_inv q := by
    simp only [sigmaVal]
    calc
      1 - ((n + 1 : ℕ) : R) * ((1 - q) * ((hR.unit⁻¹ : Rˣ) : R))
        = 1 - (1 - q) * (((n + 1 : ℕ) : R) * ((hR.unit⁻¹ : Rˣ) : R)) := by ring
      _ = 1 - (1 - q) * 1 := by rw [unit_mul_inv_self hR]
      _ = q := by ring

theorem sigmaNormEquiv_zero {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    (hR : IsUnit ((n + 1 : ℕ) : R)) :
    sigmaNormEquiv n R hR (NaryEllipticRing.one n) = 1 :=
  sigmaVal_zero n (R := R)

theorem sigmaNormEquiv_circ {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    (hR : IsUnit ((n + 1 : ℕ) : R)) (x y : NEll n R) :
    sigmaNormEquiv n R hR (NaryEllipticRing.circ n x y) =
      sigmaNormEquiv n R hR x * sigmaNormEquiv n R hR y :=
  sigmaVal_circ n x y

@[simp]
theorem sigmaVal_sigmaNormEquiv_symm {n : ℕ} {R : Type*} [CommRing R]
    (hR : IsUnit ((n + 1 : ℕ) : R)) (q : R) :
    sigmaVal n ((sigmaNormEquiv n R hR).symm q) = q :=
  (sigmaNormEquiv n R hR).apply_symm_apply q

/-- When `IsUnit ((n + 1 : ℕ) : R)`, `Σₙ` induces a commutative monoid isomorphism
`(NEll n R, ∘ₙ, 0) ≃* (R, *, 1)`. -/
noncomputable def sigmaNormMulEquiv (n : ℕ) (R : Type*) [CommRing R] [Fact (2 ≤ n)]
    (hR : IsUnit ((n + 1 : ℕ) : R)) :
    let _ := NaryEllipticRing.toCommMonoid n (NEll n R)
    NEll n R ≃* R :=
  let _ := NaryEllipticRing.toCommMonoid n (NEll n R)
  { toEquiv := sigmaNormEquiv n R hR
    map_mul' := fun x y ↦ sigmaVal_circ n x y }

theorem sigmaNormMulEquiv_apply {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    (hR : IsUnit ((n + 1 : ℕ) : R)) (x : NEll n R) :
    (let _ := NaryEllipticRing.toCommMonoid n (NEll n R)
     sigmaNormMulEquiv n R hR x) = sigmaVal n x :=
  rfl

theorem sigmaVal_sigmaNormMulEquiv_symm {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    (hR : IsUnit ((n + 1 : ℕ) : R)) (q : R) :
    (let _ := NaryEllipticRing.toCommMonoid n (NEll n R)
     sigmaVal n ((sigmaNormMulEquiv n R hR).symm q)) = q :=
  sigmaVal_sigmaNormEquiv_symm hR q

/-- When `IsUnit ((n + 1 : ℕ) : R)`, `NEll n R` is `∘ₙ`-cancellative iff `R` is an integral
domain. -/
theorem isNaryCancellative_iff_isDomain {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    [Nontrivial R] (hR : IsUnit ((n + 1 : ℕ) : R)) :
    IsNaryCancellative n (NEll n R) ↔ IsDomain R := by
  rw [isNaryCancellative_iff]
  constructor
  · intro hreg
    have : IsCancelMulZero R :=
      { mul_left_cancel_of_ne_zero := fun {a} ha {b c} hbc ↦ by
          have hdiff : (b - c) * a = 0 := by linear_combination hbc
          have h0 : b - c = 0 := hreg a (b - c) ⟨(sigmaNormEquiv n R hR).symm a,
            (sigmaNormEquiv n R hR).apply_symm_apply a⟩ ha hdiff
          exact sub_eq_zero.mp h0
        mul_right_cancel_of_ne_zero := fun {b} hb {a c} hac ↦ by
          have hdiff : (a - c) * b = 0 := by linear_combination hac
          have h0 : a - c = 0 := hreg b (a - c) ⟨(sigmaNormEquiv n R hR).symm b,
            (sigmaNormEquiv n R hR).apply_symm_apply b⟩ hb hdiff
          exact sub_eq_zero.mp h0 }
    exact IsDomain.mk
  · intro hdom a b _ ha hmul
    exact (mul_eq_zero.mp hmul).resolve_right ha

/-- When `n + 1` is not invertible, `∘ₙ`-cancellativity is strictly weaker than `IsDomain R`:
`NEll 2 (ZMod 9)` is `∘₂`-cancellative even though `ZMod 9` is not an integral domain. -/
theorem isNaryCancellative_zmod9 :
    let _ : Fact (2 ≤ 2) := ⟨by decide⟩
    IsNaryCancellative 2 (NEll 2 (ZMod 9)) ∧ ¬ IsDomain (ZMod 9) := by
  have _ : Fact (2 ≤ 2) := ⟨by decide⟩
  refine ⟨?_, ?_⟩
  · rw [isNaryCancellative_iff]
    rintro a b ⟨x, rfl⟩ _ hmul
    have hunit : IsUnit (sigmaVal 2 x) := by
      rcases x with ⟨v⟩
      fin_cases v <;> decide
    exact hunit.mul_left_eq_zero.mp hmul
  · intro hdom
    have h0 : (3 : ZMod 9) * 3 = 0 := by decide
    rcases mul_eq_zero.mp h0 with h3 | h3 <;> exact absurd h3 (by decide)

/-- When `IsUnit ((n + 1 : ℕ) : R)`, `a : NEll n R` with `IsUnit (sigmaVal n a)` has explicit
`∘ₙ`-inverse `-a / Σₙ(a) = zeroElem * (1 - (Σₙ(a))⁻¹)`. -/
theorem circ_inverse_formula {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    (hR : IsUnit ((n + 1 : ℕ) : R)) (a : NEll n R) (ha : IsUnit (sigmaVal n a)) :
    NaryEllipticRing.circ n a ⟨-a.val * ((ha.unit⁻¹ : Rˣ) : R)⟩ = NaryEllipticRing.one n ∧
    ⟨-a.val * ((ha.unit⁻¹ : Rˣ) : R)⟩ =
      (⟨((hR.unit⁻¹ : Rˣ) : R) * (1 - ((ha.unit⁻¹ : Rˣ) : R))⟩ : NEll n R) := by
  have ha_mul := unit_mul_inv_self ha
  have hinv := inv_unit_mul_self hR
  have hsig : ((n + 1 : ℕ) : R) * a.val = 1 - sigmaVal n a := by simp [sigmaVal]
  have h1 : NaryEllipticRing.circ n a ⟨-a.val * ((ha.unit⁻¹ : Rˣ) : R)⟩ =
      NaryEllipticRing.one n := by
    apply (sigmaNormEquiv n R hR).injective
    rw [sigmaNormEquiv_circ, sigmaNormEquiv_zero]
    change sigmaVal n a * (1 - ((n + 1 : ℕ) : R) * (-a.val * ((ha.unit⁻¹ : Rˣ) : R))) = 1
    calc
      sigmaVal n a * (1 - ((n + 1 : ℕ) : R) * (-a.val * ((ha.unit⁻¹ : Rˣ) : R)))
        = sigmaVal n a + (((n + 1 : ℕ) : R) * a.val) * (sigmaVal n a * ((ha.unit⁻¹ : Rˣ) : R)) := by
          ring
      _ = sigmaVal n a + (1 - sigmaVal n a) * 1 := by rw [hsig, ha_mul]
      _ = 1 := by ring
  refine ⟨h1, ?_⟩
  apply ext
  calc
    -a.val * ((ha.unit⁻¹ : Rˣ) : R)
      = (((hR.unit⁻¹ : Rˣ) : R) * ((n + 1 : ℕ) : R)) * (-a.val * ((ha.unit⁻¹ : Rˣ) : R)) := by
        rw [hinv, one_mul]
    _ = ((hR.unit⁻¹ : Rˣ) : R) * (-(((n + 1 : ℕ) : R) * a.val) * ((ha.unit⁻¹ : Rˣ) : R)) := by
        ring
    _ = ((hR.unit⁻¹ : Rˣ) : R) * (-(1 - sigmaVal n a) * ((ha.unit⁻¹ : Rˣ) : R)) := by
        rw [hsig]
    _ = ((hR.unit⁻¹ : Rˣ) : R) * (sigmaVal n a * ((ha.unit⁻¹ : Rˣ) : R) -
          ((ha.unit⁻¹ : Rˣ) : R)) := by ring
    _ = ((hR.unit⁻¹ : Rˣ) : R) * (1 - ((ha.unit⁻¹ : Rˣ) : R)) := by rw [ha_mul]

/-- In a nontrivial ring with `IsUnit ((n + 1 : ℕ) : R)`, the absorbing zero element `zeroElem`
has no `∘ₙ`-inverse. -/
theorem zeroElem_not_isCircUnit {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)] [Nontrivial R]
    (hR : IsUnit ((n + 1 : ℕ) : R)) :
    ¬ IsCircUnit n (zeroElem n R hR) := by
  rw [isCircUnit_iff_isUnit_sigmaVal, sigmaVal_zeroElem]
  exact not_isUnit_zero

/-- Ideal-cancellativity of `NEll n R` in the category where `n + 1` is invertible: there exist
a commutative ring `S` with `IsUnit ((n + 1 : ℕ) : S)` and a nonempty `∘ₙ`-prime ideal `p` of
`NEll n S` such that `NEll n R ≃ NEll n S / p`. -/
def IsIdealCancellative.{u} (n : ℕ) (R : Type u) [CommRing R] [Fact (2 ≤ n)] : Prop :=
  ∃ (S : Type u) (_ : CommRing S) (_ : IsUnit ((n + 1 : ℕ) : S))
    (p : NaryEllipticIdeal n (NEll n S)),
    (p : Set (NEll n S)).Nonempty ∧ IsNaryPrimeIdeal p ∧
      Nonempty (NaryEllipticRingEquiv n (NEll n R) (QuotientRing p))

/-- Ideal-field property of `NEll n R` in the category where `n + 1` is invertible: there exist
a commutative ring `S` with `IsUnit ((n + 1 : ℕ) : S)` and a nonempty `∘ₙ`-maximal ideal `m` of
`NEll n S` such that `NEll n R ≃ NEll n S / m`. -/
def IsIdealField.{u} (n : ℕ) (R : Type u) [CommRing R] [Fact (2 ≤ n)] : Prop :=
  ∃ (S : Type u) (_ : CommRing S) (_ : IsUnit ((n + 1 : ℕ) : S))
    (m : NaryEllipticIdeal n (NEll n S)),
    (m : Set (NEll n S)).Nonempty ∧ IsNaryMaximalIdeal m ∧
      Nonempty (NaryEllipticRingEquiv n (NEll n R) (QuotientRing m))

/-- Norm-ideal correspondence when `IsUnit ((n + 1 : ℕ) : R)`:
every nonempty `n`-ary ideal `I` of `NEll n R` is `liftIdeal n fa` for a unique `fa : Ideal R`. -/
theorem existsUnique_liftIdeal_of_isUnit {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    (hR : IsUnit ((n + 1 : ℕ) : R))
    (I : NaryEllipticIdeal n (NEll n R)) (hne : (I : Set (NEll n R)).Nonempty) :
    ∃! fa : Ideal R, I = liftIdeal n fa := by
  have hn2 : 2 ≤ n := Fact.out
  have hz_mem : zeroElem n R hR ∈ I := by
    rcases hne with ⟨a, ha⟩
    have hcirc : NaryEllipticRing.circ n a (zeroElem n R hR) = zeroElem n R hR := by
      rw [NaryEllipticRing.circ_comm]
      exact (isZeroElement_zeroElem n R hR).1 a
    rw [← hcirc]
    exact I.circ_mem_right ha (zeroElem n R hR)
  have hneg_mem : ∀ x ∈ I, (sigmaNormEquiv n R hR).symm (-sigmaVal n x) ∈ I := by
    intro x hx
    let r := (sigmaNormEquiv n R hR).symm (-1)
    have hr : sigmaVal n (NaryEllipticRing.circ n r x) = -sigmaVal n x := by
      change sigmaVal n (circFun n r x) = _
      rw [sigmaVal_circ]
      have hrs : sigmaVal n r = -1 := (sigmaNormEquiv n R hR).apply_symm_apply (-1)
      rw [hrs, neg_one_mul]
    have hcirc_mem : NaryEllipticRing.circ n r x ∈ I := I.circ_mem_left r hx
    have heq : NaryEllipticRing.circ n r x = (sigmaNormEquiv n R hR).symm (-sigmaVal n x) := by
      apply (sigmaNormEquiv n R hR).injective
      change sigmaVal n (NaryEllipticRing.circ n r x) =
        (sigmaNormEquiv n R hR) ((sigmaNormEquiv n R hR).symm (-sigmaVal n x))
      rw [hr, (sigmaNormEquiv n R hR).apply_symm_apply]
    rwa [← heq]
  have hadd_mem : ∀ x y : NEll n R, x ∈ I → y ∈ I →
      (sigmaNormEquiv n R hR).symm (sigmaVal n x + sigmaVal n y) ∈ I := by
    intro x y hx hy
    let f : Fin n → NEll n R := fun i ↦
      if i.val = 0 then x else if i.val = 1 then y else zeroElem n R hR
    let w : NEll n R := op f
    have hw : w ∈ I := I.op_mem fun i ↦ by
      dsimp only [f]
      split_ifs <;> assumption
    have hsum_op : sigmaVal n w = -(sigmaVal n x + sigmaVal n y) := by
      have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
        intro h; exact absurd (congrArg Fin.val h) (by simp)
      have hsplit : ∑ i : Fin n, sigmaVal n (f i) =
          (∑ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)), sigmaVal n (f i)) +
          (∑ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n))ᶜ, sigmaVal n (f i)) := by
        rw [← Finset.sum_add_sum_compl]
      have hsig_op : sigmaVal n w = -(∑ i : Fin n, sigmaVal n (f i)) := by
        simp only [w, sigmaVal, val_op, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        push_cast; ring
      have h12 : ∑ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)), sigmaVal n (f i) =
          sigmaVal n x + sigmaVal n y := by
        rw [Finset.sum_pair hne01]
        simp [f]
      have hrest : ∑ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n))ᶜ,
          sigmaVal n (f i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton] at hi
        push Not at hi
        have hi0 : i.val ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
        have hi1 : i.val ≠ 1 := fun h ↦ hi.2 (Fin.ext h)
        simp [f, hi0, hi1]
      rw [hsig_op, hsplit, h12, hrest, add_zero]
    have hneg_w := hneg_mem w hw
    have heq : (sigmaNormEquiv n R hR).symm (sigmaVal n x + sigmaVal n y) =
        (sigmaNormEquiv n R hR).symm (-sigmaVal n w) := by
      rw [hsum_op, neg_neg]
    rwa [heq]
  let fa : Ideal R :=
    { carrier := sigmaVal n '' (I : Set (NEll n R))
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        refine ⟨(sigmaNormEquiv n R hR).symm (sigmaVal n x + sigmaVal n y),
          hadd_mem x y hx hy, ?_⟩
        exact (sigmaNormEquiv n R hR).apply_symm_apply _
      zero_mem' := ⟨zeroElem n R hR, hz_mem, sigmaVal_zeroElem n R hR⟩
      smul_mem' := by
        rintro c _ ⟨x, hx, rfl⟩
        let r := (sigmaNormEquiv n R hR).symm c
        refine ⟨NaryEllipticRing.circ n r x, I.circ_mem_left r hx, ?_⟩
        change sigmaVal n (circFun n r x) = c • sigmaVal n x
        rw [sigmaVal_circ]
        have hr : sigmaVal n r = c := (sigmaNormEquiv n R hR).apply_symm_apply c
        rw [hr, smul_eq_mul] }
  refine ⟨fa, ?_, ?_⟩
  · ext y
    change y ∈ I ↔ y ∈ liftIdeal n fa
    rw [mem_liftIdeal]
    constructor
    · intro hy; exact ⟨y, hy, rfl⟩
    · rintro ⟨x, hx, hxy⟩
      have heq : x = y := (sigmaNormEquiv n R hR).injective hxy
      rwa [← heq]
  · intro fb hfb
    ext c
    constructor
    · intro hc
      refine ⟨(sigmaNormEquiv n R hR).symm c, ?_, (sigmaNormEquiv n R hR).apply_symm_apply c⟩
      rw [hfb]
      change sigmaVal n ((sigmaNormEquiv n R hR).symm c) ∈ fb
      have happ : sigmaVal n ((sigmaNormEquiv n R hR).symm c) = c :=
        (sigmaNormEquiv n R hR).apply_symm_apply c
      rwa [happ]
    · rintro ⟨x, hx, rfl⟩
      rw [hfb] at hx
      exact (mem_liftIdeal fb x).mp hx

theorem liftIdeal_injective_of_isUnit {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    (hR : IsUnit ((n + 1 : ℕ) : R)) :
    Function.Injective (liftIdeal n (R := R)) := by
  intro fa fb h
  ext c
  have hc1 : (sigmaNormEquiv n R hR).symm c ∈ liftIdeal n fa ↔
      (sigmaNormEquiv n R hR).symm c ∈ liftIdeal n fb := by rw [h]
  change sigmaVal n ((sigmaNormEquiv n R hR).symm c) ∈ fa ↔
    sigmaVal n ((sigmaNormEquiv n R hR).symm c) ∈ fb at hc1
  have happ : sigmaVal n ((sigmaNormEquiv n R hR).symm c) = c :=
    (sigmaNormEquiv n R hR).apply_symm_apply c
  rwa [happ] at hc1

/-- When `IsUnit ((n + 1 : ℕ) : R)` and `Nontrivial R`, `NEll n R` is an `n`-ary elliptic field
iff `R` is a classical field. -/
theorem isNaryField_iff_isField {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)] [Nontrivial R]
    (hR : IsUnit ((n + 1 : ℕ) : R)) :
    IsNaryField n (NEll n R) ↔ IsField R := by
  constructor
  · intro hF
    refine ⟨exists_pair_ne R, mul_comm, fun {a} ha ↦ ?_⟩
    obtain ⟨x, hx⟩ := (sigmaNormEquiv n R hR).surjective a
    have hx' : sigmaVal n x = a := hx
    rcases hF x with habs | hunit
    · exact absurd ((sigmaVal_eq_zero_iff_isAbsorbing x).mpr habs) (hx'.symm ▸ ha)
    · rw [isCircUnit_iff_isUnit_sigmaVal, hx'] at hunit
      rcases hunit with ⟨u, hu⟩
      exact ⟨(u⁻¹ : Rˣ), by rw [← hu]; exact_mod_cast Units.mul_inv u⟩
  · intro hfield x
    by_cases h0 : sigmaVal n x = 0
    · exact Or.inl ((sigmaVal_eq_zero_iff_isAbsorbing x).mp h0)
    · right
      rw [isCircUnit_iff_isUnit_sigmaVal]
      obtain ⟨b, hb⟩ := hfield.mul_inv_cancel h0
      exact isUnit_iff_exists_inv.mpr ⟨b, hb⟩

/-- When `IsUnit ((n + 1 : ℕ) : R)`, every maximal `n`-ary ideal of `NEll n R` is
`∘ₙ`-prime. -/
theorem isNaryMaximalIdeal_isNaryPrimeIdeal {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    (hR : IsUnit ((n + 1 : ℕ) : R))
    (m : NaryEllipticIdeal n (NEll n R)) (hm : IsNaryMaximalIdeal m) :
    IsNaryPrimeIdeal m := by
  by_cases hne : (m : Set (NEll n R)).Nonempty
  · obtain ⟨fa, hfa, _⟩ := existsUnique_liftIdeal_of_isUnit hR m hne
    have hfa_max : fa.IsMaximal := by
      refine ⟨?_, fun fb hlt ↦ ?_⟩
      · intro htop
        apply hm.1
        rw [hfa, htop, liftIdeal_eq_top_iff]
      · have hmlt : m < liftIdeal n fb := by
          refine lt_of_le_of_ne (hfa ▸ liftIdeal_mono hlt.le) ?_
          intro heq
          apply hlt.ne
          exact liftIdeal_injective_of_isUnit hR (hfa.symm.trans heq)
        have htop := hm.2 (liftIdeal n fb) hmlt
        rwa [liftIdeal_eq_top_iff] at htop
    have : fa.IsPrime := hfa_max.isPrime
    rw [hfa]
    exact isNaryPrimeIdeal_liftIdeal
  · have hbot : m = ⊥ := by
      ext x
      rw [Set.not_nonempty_iff_eq_empty] at hne
      change x ∈ (m : Set (NEll n R)) ↔ x ∈ (⊥ : NaryEllipticIdeal n (NEll n R))
      rw [hne]
      simp [NaryEllipticIdeal.mem_bot]
    rw [hbot]
    exact NaryEllipticIdeal.isNaryPrimeIdeal_bot

private noncomputable def quotBotEquiv (n : ℕ) (R : Type*) [CommRing R] [Fact (2 ≤ n)] :
    NaryEllipticRingEquiv n (NEll n R) (NEll n (R ⧸ (⊥ : Ideal R))) :=
  let e_ring : R ≃+* R ⧸ (⊥ : Ideal R) :=
    RingEquiv.ofBijective (Ideal.Quotient.mk (⊥ : Ideal R))
      ⟨fun a b h ↦ by
        have h' := Ideal.Quotient.eq.mp h
        rw [Ideal.mem_bot, sub_eq_zero] at h'
        exact h',
       Ideal.Quotient.mk_surjective⟩
  { toEquiv :=
      { toFun := fun x ↦ ⟨e_ring x.val⟩
        invFun := fun y ↦ ⟨e_ring.symm y.val⟩
        left_inv := fun ⟨x⟩ ↦ by apply ext; simp
        right_inv := fun ⟨y⟩ ↦ by apply ext; simp }
    map_op' := fun a ↦ by apply ext; simp [val_op, map_sub, map_one, map_sum]
    map_one' := by apply ext; simp
    map_circ' := fun a b ↦ by
      apply ext
      simp [val_circ, map_sub, map_add, map_mul, map_natCast] }

/-- Characterization of `n`-ary elliptic fields in the invertible case: when
`IsUnit ((n + 1 : ℕ) : R)` and `Nontrivial R`, all four conditions are equivalent:
(i) `IsNaryField n (NEll n R)`, (ii) `IsField R`,
(iii) `(⊥ : Ideal R).IsMaximal ∧ Nonempty (NEll n R ≃ NEll n (R ⧸ ⊥))`, and
(iv) `J((0)) = {z_R}` and every `n`-ary ideal of `NEll n R` is `⊥`, `J((0))`, or `⊤`. -/
theorem isNaryField_char_tfae {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)] [Nontrivial R]
    (hR : IsUnit ((n + 1 : ℕ) : R)) :
    [ IsNaryField n (NEll n R),
      IsField R,
      (⊥ : Ideal R).IsMaximal ∧
        Nonempty (NaryEllipticRingEquiv n (NEll n R) (NEll n (R ⧸ (⊥ : Ideal R)))),
      (liftIdeal n (⊥ : Ideal R) : Set (NEll n R)) = {zeroElem n R hR} ∧
        ∀ I : NaryEllipticIdeal n (NEll n R),
          I = ⊥ ∨ I = liftIdeal n (⊥ : Ideal R) ∨ I = ⊤ ].TFAE := by
  have h12 : IsNaryField n (NEll n R) ↔ IsField R := isNaryField_iff_isField hR
  have h23 : IsField R ↔ ((⊥ : Ideal R).IsMaximal ∧
      Nonempty (NaryEllipticRingEquiv n (NEll n R) (NEll n (R ⧸ (⊥ : Ideal R))))) := by
    constructor
    · intro hfield
      let : Field R := hfield.toField
      exact ⟨Ideal.bot_isMaximal, ⟨quotBotEquiv n R⟩⟩
    · rintro ⟨hmax, _⟩
      let : Field (R ⧸ (⊥ : Ideal R)) := Ideal.Quotient.field (⊥ : Ideal R)
      have hdiv : ∀ {a : R}, a ≠ 0 → ∃ b : R, a * b = 1 := by
        intro a ha
        have hq : Ideal.Quotient.mk (⊥ : Ideal R) a ≠ 0 := by
          intro h0
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot] at h0
          exact ha h0
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (⊥ : Ideal R) a)⁻¹
        refine ⟨b, ?_⟩
        have hmul : Ideal.Quotient.mk (⊥ : Ideal R) (a * b) = 1 := by
          rw [map_mul, hb, mul_inv_cancel₀ hq]
        have hdiff : Ideal.Quotient.mk (⊥ : Ideal R) (a * b - 1) = 0 := by
          rw [map_sub, hmul, map_one, sub_self]
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot, sub_eq_zero] at hdiff
        exact hdiff
      exact ⟨exists_pair_ne R, mul_comm, hdiv⟩
  have h24 : IsField R ↔ ((liftIdeal n (⊥ : Ideal R) : Set (NEll n R)) = {zeroElem n R hR} ∧
      ∀ I : NaryEllipticIdeal n (NEll n R),
        I = ⊥ ∨ I = liftIdeal n (⊥ : Ideal R) ∨ I = ⊤) := by
    have hbot_set : (liftIdeal n (⊥ : Ideal R) : Set (NEll n R)) = {zeroElem n R hR} := by
      ext x
      change x ∈ liftIdeal n (⊥ : Ideal R) ↔ x = zeroElem n R hR
      rw [mem_liftIdeal, Ideal.mem_bot]
      constructor
      · intro hx
        apply (sigmaNormEquiv n R hR).injective
        change sigmaVal n x = sigmaVal n (zeroElem n R hR)
        rw [hx, sigmaVal_zeroElem]
      · rintro rfl
        exact sigmaVal_zeroElem n R hR
    constructor
    · intro hfield
      refine ⟨hbot_set, fun I ↦ ?_⟩
      by_cases hne : (I : Set (NEll n R)).Nonempty
      · obtain ⟨fa, rfl, _⟩ := existsUnique_liftIdeal_of_isUnit hR I hne
        let : Field R := hfield.toField
        rcases Ideal.eq_bot_or_top fa with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (liftIdeal_eq_top_iff (⊤ : Ideal R) |>.mpr rfl))
      · left
        ext x
        rw [Set.not_nonempty_iff_eq_empty] at hne
        change x ∈ (I : Set (NEll n R)) ↔ x ∈ (⊥ : NaryEllipticIdeal n (NEll n R))
        rw [hne]
        simp [NaryEllipticIdeal.mem_bot]
    · rintro ⟨_, htriv⟩
      refine ⟨exists_pair_ne R, mul_comm, fun {a} ha ↦ ?_⟩
      rcases htriv (liftIdeal n (Ideal.span {a})) with hbot | hzero | htop
      · exfalso
        have hz : zeroElem n R hR ∈ liftIdeal n (Ideal.span {a}) := by
          rw [mem_liftIdeal, sigmaVal_zeroElem]; exact Ideal.zero_mem _
        rw [hbot] at hz
        exact (NaryEllipticIdeal.mem_bot (n := n) (A := NEll n R)) hz
      · exfalso
        have hsp_bot : Ideal.span {a} = ⊥ := liftIdeal_injective_of_isUnit hR hzero
        have ha0 : a ∈ (⊥ : Ideal R) := hsp_bot ▸ Ideal.subset_span rfl
        exact ha ha0
      · rw [liftIdeal_eq_top_iff, Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
        rcases htop with ⟨b, hb⟩
        exact ⟨b, hb.symm⟩
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 2 ↔ 4 := h24
  tfae_finish

/-- When `IsUnit ((n + 1 : ℕ) : R)`, `Nontrivial R`, and `IsNaryCancellative n (NEll n R)`,
`NEll n R` is ideal-cancellative via `NEll n R ≃ NEll n R / J(⊥)`. -/
theorem isNaryCancellative.isIdealCancellative {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    [Nontrivial R] (hR : IsUnit ((n + 1 : ℕ) : R)) (hcan : IsNaryCancellative n (NEll n R)) :
    IsIdealCancellative n R := by
  have hdom : IsDomain R := (isNaryCancellative_iff_isDomain hR).mp hcan
  have : (⊥ : Ideal R).IsPrime := Ideal.isPrime_bot
  refine ⟨R, inferInstance, hR, liftIdeal n (⊥ : Ideal R), ⟨zeroElem n R hR, ?_⟩,
    isNaryPrimeIdeal_liftIdeal, ?_⟩
  · simp [mem_liftIdeal, sigmaVal_zeroElem]
  · exact ⟨(quotBotEquiv n R).trans
      (quotientLiftIdealEquiv (n := n) (⊥ : Ideal R) hR).symm⟩

/-- When `IsUnit ((n + 1 : ℕ) : R)` and `Nontrivial R`, `IsNaryField n (NEll n R)` implies
`IsIdealField n R`. -/
theorem isNaryField.isIdealField {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)] [Nontrivial R]
    (hR : IsUnit ((n + 1 : ℕ) : R)) (hF : IsNaryField n (NEll n R)) :
    IsIdealField n R := by
  have hfield : IsField R := (isNaryField_iff_isField hR).mp hF
  let : Field R := hfield.toField
  have hmax_bot : (⊥ : Ideal R).IsMaximal := Ideal.bot_isMaximal
  have hmax_nary : IsNaryMaximalIdeal (liftIdeal n (⊥ : Ideal R)) := by
    refine ⟨?_, fun I hlt ↦ ?_⟩
    · rw [ne_eq, liftIdeal_eq_top_iff]; exact bot_ne_top
    · have hne : (I : Set (NEll n R)).Nonempty := by
        obtain ⟨x, hx⟩ := IsConcreteLE.exists_of_lt hlt
        exact ⟨x, hx.1⟩
      obtain ⟨fa, rfl, _⟩ := existsUnique_liftIdeal_of_isUnit hR I hne
      have hfa_lt : (⊥ : Ideal R) < fa := by
        refine lt_of_le_of_ne bot_le ?_
        intro heq
        apply hlt.ne
        rw [heq]
      rw [liftIdeal_eq_top_iff]
      by_contra hntop
      have hbot_eq := hmax_bot.eq_of_le hntop hfa_lt.le
      exact hfa_lt.ne hbot_eq
  refine ⟨R, inferInstance, hR, liftIdeal n (⊥ : Ideal R),
    ⟨zeroElem n R hR, ?_⟩, hmax_nary, ?_⟩
  · simp [mem_liftIdeal, sigmaVal_zeroElem]
  · exact ⟨(quotBotEquiv n R).trans
      (quotientLiftIdealEquiv (n := n) (⊥ : Ideal R) hR).symm⟩

private theorem isNaryCancellative_of_equiv {n : ℕ} {A B : Type*}
    [NaryEllipticRing n A] [NaryEllipticRing n B]
    (e : NaryEllipticRingEquiv n A B) (hB : IsNaryCancellative n B) :
    IsNaryCancellative n A := by
  intro a b c hab
  have heq : NaryEllipticRing.circ n (e a) (e b) = NaryEllipticRing.circ n (e a) (e c) := by
    change NaryEllipticRing.circ n (e.toNaryEllipticRingHom a) (e.toNaryEllipticRingHom b) =
      NaryEllipticRing.circ n (e.toNaryEllipticRingHom a) (e.toNaryEllipticRingHom c)
    rw [← e.toNaryEllipticRingHom.map_circ, ← e.toNaryEllipticRingHom.map_circ, hab]
  rcases hB (e a) (e b) (e c) heq with hbc | habs
  · exact Or.inl (e.injective hbc)
  · right
    intro x
    apply e.injective
    change e.toNaryEllipticRingHom (NaryEllipticRing.circ n a x) = e.toNaryEllipticRingHom a
    rw [e.toNaryEllipticRingHom.map_circ]
    exact habs (e x)

private theorem isNaryField_of_equiv {n : ℕ} {A B : Type*}
    [NaryEllipticRing n A] [NaryEllipticRing n B]
    (e : NaryEllipticRingEquiv n A B) (hB : IsNaryField n B) :
    IsNaryField n A := by
  intro a
  rcases hB (e a) with habs | ⟨b, hb⟩
  · left
    intro x
    apply e.injective
    change e.toNaryEllipticRingHom (NaryEllipticRing.circ n a x) = e.toNaryEllipticRingHom a
    rw [e.toNaryEllipticRingHom.map_circ]
    exact habs (e x)
  · right
    refine ⟨e.symm b, e.injective ?_⟩
    change e.toNaryEllipticRingHom (NaryEllipticRing.circ n a (e.symm b)) =
      e.toNaryEllipticRingHom (NaryEllipticRing.one n)
    rw [e.toNaryEllipticRingHom.map_circ]
    change NaryEllipticRing.circ n (e a) (e.toEquiv (e.toEquiv.symm b)) =
      e.toNaryEllipticRingHom (NaryEllipticRing.one n)
    rw [e.toEquiv.apply_symm_apply, hb]
    exact e.toNaryEllipticRingHom.map_one.symm

/-- Ideal-cancellativity implies `∘ₙ`-cancellativity of `NEll n R`. -/
theorem IsIdealCancellative.isNaryCancellative {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    (hcan : IsIdealCancellative n R) :
    IsNaryCancellative n (NEll n R) := by
  rcases hcan with ⟨S, _, hS, p, hp_ne, hp, ⟨e⟩⟩
  obtain ⟨fq, hfq, _⟩ := existsUnique_liftIdeal_of_isUnit hS p hp_ne
  subst hfq
  have hfq_prime : fq.IsPrime := by
    refine ⟨?_, fun {a b} hab ↦ ?_⟩
    · intro htop; apply hp.1; rw [htop, liftIdeal_eq_top_iff]
    · have hmem : NaryEllipticRing.circ n ((sigmaNormEquiv n S hS).symm a)
          ((sigmaNormEquiv n S hS).symm b) ∈ liftIdeal n fq := by
        rw [mem_liftIdeal]
        change sigmaVal n (circFun n _ _) ∈ fq
        rw [sigmaVal_circ, sigmaVal_sigmaNormEquiv_symm, sigmaVal_sigmaNormEquiv_symm]
        exact hab
      rcases hp.2 _ _ hmem with ha | hb
      · left
        rw [mem_liftIdeal, sigmaVal_sigmaNormEquiv_symm] at ha
        exact ha
      · right
        rw [mem_liftIdeal, sigmaVal_sigmaNormEquiv_symm] at hb
        exact hb
  have : Nontrivial (S ⧸ fq) := Ideal.Quotient.nontrivial_iff.mpr hfq_prime.ne_top
  have : IsDomain (S ⧸ fq) := Ideal.Quotient.isDomain fq
  have hQ : IsUnit ((n + 1 : ℕ) : S ⧸ fq) := by
    simpa [map_natCast] using hS.map (Ideal.Quotient.mk fq)
  have hcan_Q : IsNaryCancellative n (NEll n (S ⧸ fq)) :=
    (isNaryCancellative_iff_isDomain hQ).mpr inferInstance
  exact isNaryCancellative_of_equiv (e.trans (quotientLiftIdealEquiv fq hS)) hcan_Q

/-- When `IsUnit ((n + 1 : ℕ) : R)` and `Nontrivial R`, `NEll n R` is `∘ₙ`-cancellative iff it
is ideal-cancellative. -/
theorem isNaryCancellative_iff_isIdealCancellative {n : ℕ} {R : Type*} [CommRing R]
    [Fact (2 ≤ n)] [Nontrivial R] (hR : IsUnit ((n + 1 : ℕ) : R)) :
    IsNaryCancellative n (NEll n R) ↔ IsIdealCancellative n R :=
  ⟨isNaryCancellative.isIdealCancellative hR, IsIdealCancellative.isNaryCancellative⟩

/-- Being an ideal-field implies `IsNaryField n (NEll n R)`. -/
theorem IsIdealField.isNaryField {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    (hF : IsIdealField n R) :
    IsNaryField n (NEll n R) := by
  rcases hF with ⟨S, _, hS, m, hm_ne, hm, ⟨e⟩⟩
  obtain ⟨fm, hfm, _⟩ := existsUnique_liftIdeal_of_isUnit hS m hm_ne
  subst hfm
  have hfm_max : fm.IsMaximal := by
    refine ⟨?_, fun fb hlt ↦ ?_⟩
    · intro htop; apply hm.1; rw [htop, liftIdeal_eq_top_iff]
    · have hmlt : liftIdeal n fm < liftIdeal n fb :=
        lt_of_le_of_ne (liftIdeal_mono hlt.le) fun heq ↦
          hlt.ne (liftIdeal_injective_of_isUnit hS heq)
      have htop := hm.2 (liftIdeal n fb) hmlt
      rwa [liftIdeal_eq_top_iff] at htop
  let instField := Ideal.Quotient.field fm
  have : Nontrivial (S ⧸ fm) := inferInstance
  have hQ : IsUnit ((n + 1 : ℕ) : S ⧸ fm) := by
    simpa [map_natCast] using hS.map (Ideal.Quotient.mk fm)
  have hfield_Q : IsField (S ⧸ fm) := by
    refine ⟨exists_pair_ne (S ⧸ fm), mul_comm, fun {a} ha ↦ ?_⟩
    exact ⟨a⁻¹, mul_inv_cancel₀ ha⟩
  have hF_Q : IsNaryField n (NEll n (S ⧸ fm)) :=
    (isNaryField_iff_isField hQ).mpr hfield_Q
  exact isNaryField_of_equiv (e.trans (quotientLiftIdealEquiv fm hS)) hF_Q

/-- When `IsUnit ((n + 1 : ℕ) : R)` and `Nontrivial R`, `NEll n R` is an `n`-ary elliptic field
iff it is an ideal-field. -/
theorem isNaryField_iff_isIdealField {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    [Nontrivial R] (hR : IsUnit ((n + 1 : ℕ) : R)) :
    IsNaryField n (NEll n R) ↔ IsIdealField n R :=
  ⟨isNaryField.isIdealField hR, IsIdealField.isNaryField⟩

/-- Every ideal-field is ideal-cancellative. -/
theorem IsIdealField.isIdealCancellative {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    (hF : IsIdealField n R) :
    IsIdealCancellative n R := by
  rcases hF with ⟨S, _, hS, m, hm_ne, hm_max, ⟨e⟩⟩
  exact ⟨S, inferInstance, hS, m, hm_ne, isNaryMaximalIdeal_isNaryPrimeIdeal hS m hm_max, ⟨e⟩⟩

end InvertibleBaseRing

end InvertibleCase

end Papers.arxiv_2605_16974

