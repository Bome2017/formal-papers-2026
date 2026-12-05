module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Na Zhang, "Basis Rigidity of
   the AES S-box and Generic Rigidity of Inversion under Affine Transformations",
   arXiv:2609.13644 (v1), https://arxiv.org/abs/2609.13644. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13644.LinearizedCoeffs
public import PaperLib.FieldTheory.Finite.SubfieldLattice

import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Centralizers of Semilinear Maps

This module formalizes Section 3.3 (`\label{centralizers_semilinear_maps}`) of
`arXiv:2609.13644v1` under standard Lean axioms, establishing the centralizer algebra `Z(T)` of
an `\mathbb{F}_2`-linear automorphism `T`, the cardinality upper bound `|C_G(T)| \le 2^{\dim Z(T)}`,
and exact `\mathbb{F}_2`-dimension formulas for the centralizers of multiplication maps `M_a` and
semilinear candidates `T_{a,r} = M_a \sigma^r`:

1. **Centralizer algebra and cardinality bound (`\label{def:centralizer-algebra}`)**: for
   `T : F \simeqₗ[\mathbb{Z}/2\mathbb{Z}] F`, `centralizerAlgebra T` is the
   `\mathbb{F}_2`-subalgebra `{L \in \mathrm{End}_{\mathbb{F}_2}(F) : L T = T L}`, containing the
   group centralizer `C_G(T)` via injective coercion and yielding
   `|C_G(T)| \le |Z(T)| = 2^{\dim_{\mathbb{F}_2} Z(T)}`.
2. **Centralizer of multiplication maps (`\label{lem:multiplication-centralizer}`)**: for
   `a \in F^\times` with `e_a = [\mathbb{F}_2(a) : \mathbb{F}_2]`,
   `Z(M_a) \simeq \mathrm{End}_{\mathbb{F}_{2^{e_a}}}(F)` and
   `\dim_{\mathbb{F}_2} Z(M_a) = n^2 / e_a`.
3. **Centralizer of twisted semilinear maps (`\label{lem:twisted-centralizer}` and `\label{eq6}`)**:
   for `1 \le r < n` with `d_r = \gcd(n, r)`, `z_{a,r} = N_{F/\mathbb{F}_{2^{d_r}}}(a)`, and
   `e_{a,r} = [\mathbb{F}_2(z_{a,r}) : \mathbb{F}_2]`, the linearized polynomial characterization
   `\ell_i^{2^r} = a^{2^i - 1} \ell_i` and multiplicative Hilbert's Theorem 90 yield
   `\dim_{\mathbb{F}_2} Z(T_{a,r}) = n d_r / e_{a,r}`, unifying all `0 \le r < n`.

## Main declarations

* `Papers.arxiv_2609_13644.centralizerAlgebra`: centralizer `\mathbb{F}_2`-subalgebra `Z(T)`
  (`\label{def:centralizer-algebra}`).
* `Papers.arxiv_2609_13644.natCard_centralizerAlgebra_eq_two_pow`,
  `Papers.arxiv_2609_13644.natCard_groupCentralizer_le_two_pow`: cardinality identity
  `|Z(T)| = 2^{\dim_{\mathbb{F}_2} Z(T)}` and group centralizer bound `|C_G(T)| \le |Z(T)|`.
* `Papers.arxiv_2609_13644.candNormDegree`: relative-norm subfield degree
  `e_{a,r} = [\mathbb{F}_2(z_{a,r}) : \mathbb{F}_2]` with `r = 0` specialization
  `candNormDegree_zero`.
* `Papers.arxiv_2609_13644.centralizerAlgebraMulEquiv`,
  `Papers.arxiv_2609_13644.finrank_centralizerAlgebra_mulLinearEquiv`: identification
  `Z(M_a) \simeq \mathrm{End}_{\mathbb{F}_2(a)}(F)` and dimension formula `\dim Z(M_a) = n^2 / e_a`
  (`\label{lem:multiplication-centralizer}`).
* `Papers.arxiv_2609_13644.twistedCoeffSubmodule`,
  `Papers.arxiv_2609_13644.centralizerAlgebraSemilinearEquiv`,
  `Papers.arxiv_2609_13644.finrank_centralizerAlgebra_semilinearCand`: linearized eigenspace
  decomposition and dimension formula `\dim Z(T_{a,r}) = n d_r / e_{a,r}` for `1 \le r < n`
  (`\label{lem:twisted-centralizer}`).
* `Papers.arxiv_2609_13644.finrank_centralizerAlgebra_semilinearCand_unified`,
  `Papers.arxiv_2609_13644.natCard_groupCentralizer_semilinearCand_le`: unified centralizer
  dimension formula (`\label{eq6}`) and cardinality bound for all `0 \le r < n`.

## Source correspondence

* `main.tex` (`arXiv:2609.13644v1`):
  * `\label{def:centralizer-algebra}`: `centralizerAlgebra`, `centralizerAlgebra_def`,
    `mem_centralizerAlgebra`, `natCard_centralizerAlgebra_eq_two_pow`,
    `natCard_groupCentralizer_le_two_pow`
  * `\label{lem:multiplication-centralizer}`: `centralizerAlgebraMulEquiv`,
    `finrank_adjoin_dvd_finrank_sq`, `finrank_centralizerAlgebra_mulLinearEquiv`
  * `\label{lem:twisted-centralizer}`: `candNormDegree`, `candNormDegree_def`,
    `candNormDegree_zero`, `candNormDegree_dvd_gcd`, `candNormDegree_dvd_finrank`,
    `twistedCoeffSubmodule`, `centralizerAlgebraSemilinearEquiv`,
    `norm_pow_two_pow_sub_one_eq_one_iff_candNormDegree_dvd`,
    `finrank_centralizerAlgebra_semilinearCand`
  * `\label{eq6}`: `finrank_centralizerAlgebra_semilinearCand_unified`,
    `natCard_groupCentralizer_semilinearCand_le`
-/

public section

namespace Papers.arxiv_2609_13644

open scoped IntermediateField

/-! ### 1. Centralizer Algebra and Cardinality Bound (`def:centralizer-algebra`) -/

section CentralizerAlgebra

/-- The centralizer `\mathbb{F}_2`-subalgebra
`Z(T) = \{L \in \mathrm{End}_{\mathbb{F}_2}(F) : L T = T L\}` of an `\mathbb{F}_2`-linear
automorphism `T : F \simeqₗ[\mathbb{Z}/2\mathbb{Z}] F` (`\label{def:centralizer-algebra}`). -/
def centralizerAlgebra {F : Type*} [Field F] [Algebra (ZMod 2) F] (T : F ≃ₗ[ZMod 2] F) :
    Subalgebra (ZMod 2) (F →ₗ[ZMod 2] F) where
  carrier := {L : F →ₗ[ZMod 2] F | L ∘ₗ (T : F →ₗ[ZMod 2] F) = (T : F →ₗ[ZMod 2] F) ∘ₗ L}
  mul_mem' {L₁ L₂} h₁ h₂ := by
    change (L₁ ∘ₗ L₂) ∘ₗ (T : F →ₗ[ZMod 2] F) = (T : F →ₗ[ZMod 2] F) ∘ₗ (L₁ ∘ₗ L₂)
    calc
      (L₁ ∘ₗ L₂) ∘ₗ (T : F →ₗ[ZMod 2] F)
          = L₁ ∘ₗ (L₂ ∘ₗ (T : F →ₗ[ZMod 2] F)) := LinearMap.comp_assoc _ _ _
      _ = L₁ ∘ₗ ((T : F →ₗ[ZMod 2] F) ∘ₗ L₂) := by rw [h₂]
      _ = (L₁ ∘ₗ (T : F →ₗ[ZMod 2] F)) ∘ₗ L₂ := (LinearMap.comp_assoc _ _ _).symm
      _ = ((T : F →ₗ[ZMod 2] F) ∘ₗ L₁) ∘ₗ L₂ := by rw [h₁]
      _ = (T : F →ₗ[ZMod 2] F) ∘ₗ (L₁ ∘ₗ L₂) := LinearMap.comp_assoc _ _ _
  one_mem' := by
    change LinearMap.id ∘ₗ (T : F →ₗ[ZMod 2] F) = (T : F →ₗ[ZMod 2] F) ∘ₗ LinearMap.id
    simp
  add_mem' {L₁ L₂} h₁ h₂ := by
    change (L₁ + L₂) ∘ₗ (T : F →ₗ[ZMod 2] F) = (T : F →ₗ[ZMod 2] F) ∘ₗ (L₁ + L₂)
    rw [LinearMap.add_comp, LinearMap.comp_add, h₁, h₂]
  zero_mem' := by
    change (0 : F →ₗ[ZMod 2] F) ∘ₗ (T : F →ₗ[ZMod 2] F) =
      (T : F →ₗ[ZMod 2] F) ∘ₗ (0 : F →ₗ[ZMod 2] F)
    simp
  algebraMap_mem' c := by
    change (algebraMap (ZMod 2) (F →ₗ[ZMod 2] F) c) ∘ₗ (T : F →ₗ[ZMod 2] F) =
      (T : F →ₗ[ZMod 2] F) ∘ₗ (algebraMap (ZMod 2) (F →ₗ[ZMod 2] F) c)
    rw [Module.algebraMap_end_eq_smul_id, LinearMap.smul_comp, LinearMap.comp_smul,
      LinearMap.id_comp, LinearMap.comp_id]

/-- Carrier description of `centralizerAlgebra T`. -/
theorem centralizerAlgebra_def {F : Type*} [Field F] [Algebra (ZMod 2) F] (T : F ≃ₗ[ZMod 2] F) :
    (centralizerAlgebra T : Set (F →ₗ[ZMod 2] F)) =
      {L : F →ₗ[ZMod 2] F | L ∘ₗ (T : F →ₗ[ZMod 2] F) = (T : F →ₗ[ZMod 2] F) ∘ₗ L} := by
  unfold centralizerAlgebra
  rfl

/-- Membership criterion for `centralizerAlgebra T`: `L \in Z(T)` iff `L \circ T = T \circ L`. -/
@[simp, grind =]
theorem mem_centralizerAlgebra {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {T : F ≃ₗ[ZMod 2] F} {L : F →ₗ[ZMod 2] F} :
    L ∈ centralizerAlgebra T ↔
      L ∘ₗ (T : F →ₗ[ZMod 2] F) = (T : F →ₗ[ZMod 2] F) ∘ₗ L := by
  unfold centralizerAlgebra
  rfl

/-- Cardinality of the centralizer algebra `|Z(T)| = 2^{\dim_{\mathbb{F}_2} Z(T)}` when `F` is
finite. -/
theorem natCard_centralizerAlgebra_eq_two_pow {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (T : F ≃ₗ[ZMod 2] F) :
    Nat.card (centralizerAlgebra T) =
      2 ^ Module.finrank (ZMod 2) (centralizerAlgebra T) := by
  let b := Module.finBasis (ZMod 2) F
  have _ : Finite (F →ₗ[ZMod 2] F) :=
    Finite.of_equiv _ (LinearMap.toMatrix b b).symm.toEquiv
  have _ : Finite (centralizerAlgebra T) := Subtype.finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := centralizerAlgebra T),
    Nat.card_zmod]

/-- Upper bound `|C_G(T)| \le 2^{\dim_{\mathbb{F}_2} Z(T)}` on the group centralizer of `T` in
`\mathrm{GL}_{\mathbb{F}_2}(F)`. -/
theorem natCard_groupCentralizer_le_two_pow {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (T : F ≃ₗ[ZMod 2] F) :
    Nat.card {C : F ≃ₗ[ZMod 2] F // C * T = T * C} ≤
      2 ^ Module.finrank (ZMod 2) (centralizerAlgebra T) := by
  let b := Module.finBasis (ZMod 2) F
  have _ : Finite (F →ₗ[ZMod 2] F) :=
    Finite.of_equiv _ (LinearMap.toMatrix b b).symm.toEquiv
  have _ : Finite (centralizerAlgebra T) := Subtype.finite
  have _ : Finite (F ≃ₗ[ZMod 2] F) :=
    Finite.of_equiv _ (basisToGL b).symm.toEquiv
  let _ : Fintype {C : F ≃ₗ[ZMod 2] F // C * T = T * C} := Fintype.ofFinite _
  let _ : Fintype (centralizerAlgebra T) := Fintype.ofFinite _
  let f : {C : F ≃ₗ[ZMod 2] F // C * T = T * C} → centralizerAlgebra T :=
    fun C ↦ ⟨(C.1 : F →ₗ[ZMod 2] F), by
      rw [mem_centralizerAlgebra]
      exact congrArg LinearEquiv.toLinearMap C.2⟩
  have hfinj : Function.Injective f := by
    intro C₁ C₂ h
    ext x
    exact congrArg (fun L : centralizerAlgebra T ↦ (L : F →ₗ[ZMod 2] F) x) h
  calc
    Nat.card {C : F ≃ₗ[ZMod 2] F // C * T = T * C}
        = Fintype.card {C : F ≃ₗ[ZMod 2] F // C * T = T * C} := Nat.card_eq_fintype_card
    _ ≤ Fintype.card (centralizerAlgebra T) := Fintype.card_le_of_injective f hfinj
    _ = Nat.card (centralizerAlgebra T) := Nat.card_eq_fintype_card.symm
    _ = 2 ^ Module.finrank (ZMod 2) (centralizerAlgebra T) :=
        natCard_centralizerAlgebra_eq_two_pow T

end CentralizerAlgebra

/-! ### 2. Centralizer of Multiplication Maps (`lem:multiplication-centralizer`) -/

section MultiplicationCentralizer

private lemma linearMap_comm_mul_pow {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (L : F →ₗ[ZMod 2] F) (a : F) (ha : ∀ x : F, L (a * x) = a * L x) (k : ℕ) (x : F) :
    L (a ^ k * x) = a ^ k * L x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ha, ih, mul_assoc]

private lemma linearMap_comm_aeval_mul {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (L : F →ₗ[ZMod 2] F) (a : F) (ha : ∀ x : F, L (a * x) = a * L x)
    (p : Polynomial (ZMod 2)) (x : F) :
    L (Polynomial.aeval a p * x) = Polynomial.aeval a p * L x := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, add_mul, map_add, ih₁, ih₂, add_mul]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_mul_assoc, map_smul, linearMap_comm_mul_pow L a ha k x, smul_mul_assoc]

/-- Canonical `\mathbb{F}_2`-linear isomorphism identifying the centralizer algebra `Z(M_a)` with
`\mathrm{End}_{\mathbb{F}_2(a)}(F)` (`\label{lem:multiplication-centralizer}`). -/
noncomputable def centralizerAlgebraMulEquiv {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (a : Fˣ) :
    centralizerAlgebra (mulLinearEquiv a) ≃ₗ[ZMod 2] (F →ₗ[(ZMod 2)⟮(a : F)⟯] F) where
  toFun L :=
    { toFun := L.1
      map_add' := L.1.map_add
      map_smul' := fun y x ↦ by
        rw [RingHom.id_apply]
        have ha : ∀ z : F, L.1 ((a : F) * z) = (a : F) * L.1 z := fun z ↦ by
          have h := congrFun (congrArg DFunLike.coe (mem_centralizerAlgebra.mp L.2)) z
          simpa [LinearMap.comp_apply, mulLinearEquiv_apply] using h
        have hy_mem : (y : F) ∈ ((ZMod 2)⟮(a : F)⟯).toSubalgebra := y.2
        have halg : IsAlgebraic (ZMod 2) (a : F) :=
          (Algebra.IsAlgebraic.of_finite (ZMod 2) F).isAlgebraic (a : F)
        rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg,
          Algebra.adjoin_singleton_eq_range_aeval] at hy_mem
        obtain ⟨p, hp⟩ := hy_mem
        change L.1 ((y : F) * x) = (y : F) * L.1 x
        rw [← hp]
        exact linearMap_comm_aeval_mul L.1 (a : F) ha p x }
  invFun φ :=
    ⟨φ.restrictScalars (ZMod 2), by
      rw [mem_centralizerAlgebra]
      ext x
      let aE : (ZMod 2)⟮(a : F)⟯ :=
        ⟨(a : F), IntermediateField.mem_adjoin_simple_self (ZMod 2) (a : F)⟩
      have hsmul : φ (aE • x) = aE • φ x := φ.map_smul aE x
      change φ (mulLinearEquiv a x) = mulLinearEquiv a (φ x)
      rw [mulLinearEquiv_apply, mulLinearEquiv_apply]
      exact hsmul⟩
  left_inv L := by
    ext x
    rfl
  right_inv φ := by
    ext x
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Divisibility `[\mathbb{F}_2(a) : \mathbb{F}_2] \mid [F : \mathbb{F}_2]^2` ensuring exactness of
the division `n^2 / e_a`. -/
theorem finrank_adjoin_dvd_finrank_sq {F : Type*} [Field F]
    [Algebra (ZMod 2) F] (a : Fˣ) :
    Module.finrank (ZMod 2) (ZMod 2)⟮(a : F)⟯ ∣ (Module.finrank (ZMod 2) F) ^ 2 :=
  dvd_trans
    ⟨Module.finrank (ZMod 2)⟮(a : F)⟯ F,
      (Module.finrank_mul_finrank (ZMod 2) (ZMod 2)⟮(a : F)⟯ F).symm⟩
    (dvd_pow_self _ two_ne_zero)

/-- Dimension of the centralizer of a multiplication map `M_a`
(`\label{lem:multiplication-centralizer}`, Lemma 18): `\dim_{\mathbb{F}_2} Z(M_a) = n^2 / e_a`
where `e_a = [\mathbb{F}_2(a) : \mathbb{F}_2]`. -/
theorem finrank_centralizerAlgebra_mulLinearEquiv {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (a : Fˣ) :
    Module.finrank (ZMod 2) (centralizerAlgebra (mulLinearEquiv a)) =
      (Module.finrank (ZMod 2) F) ^ 2 /
        Module.finrank (ZMod 2) (ZMod 2)⟮(a : F)⟯ := by
  let E := (ZMod 2)⟮(a : F)⟯
  rw [(centralizerAlgebraMulEquiv a).finrank_eq]
  have h1 : Module.finrank (ZMod 2) E * Module.finrank E (F →ₗ[E] F) =
      Module.finrank (ZMod 2) (F →ₗ[E] F) :=
    Module.finrank_mul_finrank (ZMod 2) E (F →ₗ[E] F)
  have h2 : Module.finrank E (F →ₗ[E] F) = Module.finrank E F * Module.finrank E F := by
    have hmul := Module.finrank_mul_finrank E F (F →ₗ[E] F)
    rw [Module.finrank_linearMap_self] at hmul
    exact hmul.symm
  have h3 : Module.finrank (ZMod 2) E * Module.finrank E F = Module.finrank (ZMod 2) F :=
    Module.finrank_mul_finrank (ZMod 2) E F
  have hprod : Module.finrank (ZMod 2) E * Module.finrank (ZMod 2) (F →ₗ[E] F) =
      (Module.finrank (ZMod 2) F) ^ 2 := by
    calc
      Module.finrank (ZMod 2) E * Module.finrank (ZMod 2) (F →ₗ[E] F)
          = Module.finrank (ZMod 2) E *
              (Module.finrank (ZMod 2) E * (Module.finrank E F * Module.finrank E F)) := by
            rw [← h1, h2]
      _ = (Module.finrank (ZMod 2) E * Module.finrank E F) *
            (Module.finrank (ZMod 2) E * Module.finrank E F) := by ring
      _ = Module.finrank (ZMod 2) F * Module.finrank (ZMod 2) F := by rw [h3]
      _ = (Module.finrank (ZMod 2) F) ^ 2 := (sq _).symm
  rw [← hprod, Nat.mul_div_cancel_left _ Module.finrank_pos]

end MultiplicationCentralizer

/-! ### 3. Centralizer of Twisted Semilinear Maps (`lem:twisted-centralizer` and `eq6`) -/

section TwistedCentralizer

private lemma add_pow_two_pow {F : Type*} [Field F] [CharP F 2] (x y : F) (k : ℕ) :
    (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_pow_two]
    simp [CharTwo.two_eq_zero]

private lemma zmod_two_pow_two_pow (c : ZMod 2) (k : ℕ) : c ^ (2 ^ k) = c := by
  fin_cases c
  · exact zero_pow (Nat.two_pow_pos k).ne'
  · exact one_pow _

/-- Degree `e_{a,r} = [\mathbb{F}_2(z_{a,r}) : \mathbb{F}_2]` over `\mathbb{F}_2` of the
relative norm `z_{a,r} = N_{F/\mathbb{F}_{2^{\gcd(n,r)}}}(a)`. -/
noncomputable def candNormDegree {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (a : Fˣ) (r : ℕ) : ℕ :=
  Module.finrank (ZMod 2)
    (ZMod 2)⟮Algebra.norm
      (IntermediateField.frobeniusPow (ZMod 2) F
        (Nat.gcd (Module.finrank (ZMod 2) F) r)) (a : F)⟯

/-- Definitional expansion of `candNormDegree a r`. -/
theorem candNormDegree_def {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (a : Fˣ) (r : ℕ) :
    candNormDegree a r =
      Module.finrank (ZMod 2)
        (ZMod 2)⟮Algebra.norm
          (IntermediateField.frobeniusPow (ZMod 2) F
            (Nat.gcd (Module.finrank (ZMod 2) F) r)) (a : F)⟯ := by
  unfold candNormDegree
  rfl

/-- At `r = 0`, `z_{a,0} = N_{F/F}(a) = a` and `e_{a,0} = [\mathbb{F}_2(a) : \mathbb{F}_2]`. -/
@[simp]
theorem candNormDegree_zero {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F] (a : Fˣ) :
    candNormDegree a 0 = Module.finrank (ZMod 2) (ZMod 2)⟮(a : F)⟯ := by
  unfold candNormDegree
  let K := IntermediateField.frobeniusPow (ZMod 2) F
    (Nat.gcd (Module.finrank (ZMod 2) F) 0)
  have _ : Finite K := Subtype.finite
  have htop : K = ⊤ := by
    dsimp only [K]
    rw [Nat.gcd_zero_right, ← IntermediateField.finrank_top']
    exact IntermediateField.frobeniusPow_finrank (⊤ : IntermediateField (ZMod 2) F)
  have hcard : Nat.card K = Nat.card F := by
    rw [htop]
    exact Nat.card_congr IntermediateField.topEquiv.toEquiv
  have hpos : 0 < Nat.card F - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  have hpow : algebraMap K F (Algebra.norm K (a : F)) =
      (a : F) ^ ((Nat.card F - 1) / (Nat.card K - 1)) :=
    FiniteField.algebraMap_norm_eq_pow
  change ((Algebra.norm K (a : F) : K) : F) = _ at hpow
  have hnorm_coe : ((Algebra.norm K (a : F) : K) : F) = (a : F) := by
    rw [hpow, hcard, Nat.div_self hpos, pow_one]
  have halg1 : IsAlgebraic (ZMod 2) (Algebra.norm K (a : F)) :=
    (Algebra.IsAlgebraic.of_finite (ZMod 2) K).isAlgebraic _
  have halg2 : IsAlgebraic (ZMod 2) (a : F) :=
    (Algebra.IsAlgebraic.of_finite (ZMod 2) F).isAlgebraic (a : F)
  let e : (ZMod 2)⟮Algebra.norm K (a : F)⟯ ≃ₗ[ZMod 2] (ZMod 2)⟮(a : F)⟯ :=
    { toFun := fun x ↦
        ⟨((x.1 : K) : F), by
          have hx : (x.1 : K) ∈ ((ZMod 2)⟮Algebra.norm K (a : F)⟯).toSubalgebra := x.2
          rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg1,
            Algebra.adjoin_singleton_eq_range_aeval] at hx
          obtain ⟨p, hp⟩ := hx
          rw [← IntermediateField.mem_toSubalgebra,
            IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg2,
            Algebra.adjoin_singleton_eq_range_aeval]
          refine ⟨p, ?_⟩
          have hp' : (((Polynomial.aeval (Algebra.norm K (a : F)) p : K) : F)) =
              ((x.1 : K) : F) :=
            congrArg (fun u : K ↦ (u : F)) hp
          have haeval : (((Polynomial.aeval (Algebra.norm K (a : F)) p : K) : F)) =
              Polynomial.aeval (a : F) p :=
            (Polynomial.aeval_algebraMap_apply F (Algebra.norm K (a : F)) p).symm.trans
              (congrArg (fun u : F ↦ Polynomial.aeval u p) hnorm_coe)
          exact haeval.symm.trans hp'⟩
      invFun := fun y ↦
        ⟨⟨y.1, by rw [htop]; trivial⟩, by
          have hy : (y : F) ∈ ((ZMod 2)⟮(a : F)⟯).toSubalgebra := y.2
          rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg2,
            Algebra.adjoin_singleton_eq_range_aeval] at hy
          obtain ⟨p, hp⟩ := hy
          rw [← IntermediateField.mem_toSubalgebra,
            IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg1,
            Algebra.adjoin_singleton_eq_range_aeval]
          refine ⟨p, Subtype.ext ?_⟩
          have haeval : (((Polynomial.aeval (Algebra.norm K (a : F)) p : K) : F)) =
              Polynomial.aeval (a : F) p :=
            (Polynomial.aeval_algebraMap_apply F (Algebra.norm K (a : F)) p).symm.trans
              (congrArg (fun u : F ↦ Polynomial.aeval u p) hnorm_coe)
          exact haeval.trans hp⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun y ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact e.finrank_eq

/-- Divisibility `e_{a,r} \mid d_r = \gcd(n, r)` since `z_{a,r} \in \mathbb{F}_{2^{d_r}}`. -/
theorem candNormDegree_dvd_gcd {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (a : Fˣ) (r : ℕ) :
    candNormDegree a r ∣ Nat.gcd (Module.finrank (ZMod 2) F) r := by
  let K_r := IntermediateField.frobeniusPow (ZMod 2) F
    (Nat.gcd (Module.finrank (ZMod 2) F) r)
  let E_z := (ZMod 2)⟮Algebra.norm K_r (a : F)⟯
  have hdvd1 : candNormDegree a r ∣ Module.finrank (ZMod 2) K_r :=
    ⟨Module.finrank E_z K_r, (Module.finrank_mul_finrank (ZMod 2) E_z K_r).symm⟩
  have hfin : Module.finrank (ZMod 2) K_r = Nat.gcd (Module.finrank (ZMod 2) F) r :=
    IntermediateField.finrank_frobeniusPow_of_dvd (Nat.gcd_dvd_left _ r)
  rwa [hfin] at hdvd1

/-- Divisibility `e_{a,r} \mid n = [F : \mathbb{F}_2]`. -/
theorem candNormDegree_dvd_finrank {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (a : Fˣ) (r : ℕ) :
    candNormDegree a r ∣ Module.finrank (ZMod 2) F :=
  dvd_trans (candNormDegree_dvd_gcd a r) (Nat.gcd_dvd_left _ r)

/-- The `\mathbb{F}_2`-linear solution space `\{u \in F : u^{2^r} = \eta u\}` for a twisted
Frobenius eigenvalue equation. -/
def twistedCoeffSubmodule (F : Type*) [Field F] [CharP F 2] [Algebra (ZMod 2) F]
    (η : F) (r : ℕ) : Submodule (ZMod 2) F where
  carrier := {u : F | u ^ (2 ^ r) = η * u}
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq, add_pow_two_pow, hu, hv, mul_add]
  zero_mem' := by
    rw [Set.mem_ofPred_eq, zero_pow (Nat.two_pow_pos r).ne', mul_zero]
  smul_mem' c {u} hu := by
    rw [Set.mem_ofPred_eq, Algebra.smul_def, mul_pow, ← map_pow, zmod_two_pow_two_pow, hu]
    ring

/-- `\mathbb{F}_2`-linear isomorphism decomposing `Z(T_{a,r})` into the product of coefficient
solution spaces `\{u \in F : u^{2^r} = a^{2^i - 1} u\}` for `0 \le i < n`. -/
noncomputable def centralizerAlgebraSemilinearEquiv {F : Type*} [Field F] [Finite F]
    [CharP F 2] [Algebra (ZMod 2) F] (a : Fˣ) (r : ℕ) :
    centralizerAlgebra (semilinearCand a r) ≃ₗ[ZMod 2]
      (∀ i : Fin (Module.finrank (ZMod 2) F),
        twistedCoeffSubmodule F ((a : F) ^ (2 ^ i.val - 1)) r) where
  toFun L i :=
    ⟨linearizedCoeffs L.1 i,
      (comp_semilinearCand_eq_iff_linearizedCoeffs L.1 a r).mp
        (mem_centralizerAlgebra.mp L.2) i⟩
  invFun u :=
    ⟨evalLinearized F (fun i ↦ (u i : F)), by
      rw [mem_centralizerAlgebra, comp_semilinearCand_eq_iff_linearizedCoeffs]
      intro i
      rw [linearizedCoeffs_evalLinearized]
      exact (u i).2⟩
  left_inv L := by
    ext x
    exact congrFun (congrArg DFunLike.coe (evalLinearized_linearizedCoeffs L.1)) x
  right_inv u := by
    ext i
    exact congrFun (linearizedCoeffs_evalLinearized (fun j ↦ (u j : F))) i
  map_add' L₁ L₂ := by
    ext i
    exact congrFun (linearizedCoeffs_add L₁.1 L₂.1) i
  map_smul' c L := by
    ext i
    simp only [RingHom.id_apply, Pi.smul_apply, SetLike.val_smul]
    change linearizedCoeffs (c • L.1) i = c • linearizedCoeffs L.1 i
    rw [← algebraMap_smul F c L.1, linearizedCoeffs_smul, Pi.smul_apply,
      algebraMap_smul F c (linearizedCoeffs L.1 i)]

/-- Norm-one criterion for `a^{2^i - 1}` over `K_r = \mathbb{F}_{2^{d_r}}`:
`N_{F/K_r}(a^{2^i - 1}) = 1` if and only if `e_{a,r} \mid i`. -/
theorem norm_pow_two_pow_sub_one_eq_one_iff_candNormDegree_dvd {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (a : Fˣ) (r : ℕ) (i : Fin (Module.finrank (ZMod 2) F)) :
    Algebra.norm
        (IntermediateField.frobeniusPow (ZMod 2) F
          (Nat.gcd (Module.finrank (ZMod 2) F) r))
        ((a : F) ^ (2 ^ i.val - 1)) = 1 ↔
      candNormDegree a r ∣ i.val := by
  let K_r := IntermediateField.frobeniusPow (ZMod 2) F
    (Nat.gcd (Module.finrank (ZMod 2) F) r)
  have _ : Finite K_r := Subtype.finite
  let z : K_r := Algebra.norm K_r (a : F)
  have hz0 : z ≠ 0 := by
    intro h0
    have h0' : (z : F) = 0 := congrArg Subtype.val h0
    have hpow : algebraMap K_r F (Algebra.norm K_r (a : F)) =
        (a : F) ^ ((Nat.card F - 1) / (Nat.card K_r - 1)) :=
      FiniteField.algebraMap_norm_eq_pow
    change (z : F) = _ at hpow
    rw [h0'] at hpow
    exact pow_ne_zero _ a.ne_zero hpow.symm
  have hnorm_pow : Algebra.norm K_r ((a : F) ^ (2 ^ i.val - 1)) = z ^ (2 ^ i.val - 1) :=
    map_pow (Algebra.norm K_r) (a : F) (2 ^ i.val - 1)
  rw [hnorm_pow]
  have hpow_iff : z ^ (2 ^ i.val - 1) = 1 ↔ z ^ (2 ^ i.val) = z := by
    have h1 : 1 ≤ 2 ^ i.val := Nat.one_le_two_pow
    constructor
    · intro h
      calc
        z ^ (2 ^ i.val) = z ^ ((2 ^ i.val - 1) + 1) := by rw [Nat.sub_add_cancel h1]
        _ = z ^ (2 ^ i.val - 1) * z := pow_succ z _
        _ = 1 * z := by rw [h]
        _ = z := one_mul z
    · intro h
      apply mul_right_cancel₀ hz0
      rw [← pow_succ z _, Nat.sub_add_cancel h1, h, one_mul]
  rw [hpow_iff]
  have hfrob_iff : z ^ (2 ^ i.val) = z ↔
      z ∈ IntermediateField.frobeniusPow (ZMod 2) K_r i.val := by
    rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod]
  rw [hfrob_iff, ← IntermediateField.adjoin_simple_le_iff, IntermediateField.le_iff_finrank_dvd,
    IntermediateField.finrank_frobeniusPow]
  have hfinK : Module.finrank (ZMod 2) K_r = Nat.gcd (Module.finrank (ZMod 2) F) r :=
    IntermediateField.finrank_frobeniusPow_of_dvd (Nat.gcd_dvd_left _ r)
  rw [hfinK]
  change candNormDegree a r ∣ Nat.gcd i.val (Nat.gcd (Module.finrank (ZMod 2) F) r) ↔ _
  rw [Nat.dvd_gcd_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, candNormDegree_dvd_gcd a r⟩⟩

private lemma exists_unit_pow_two_pow_sub_one_of_norm_eq_one {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {r : ℕ} {η : F} (hη0 : η ≠ 0)
    (hnorm : Algebra.norm
      (IntermediateField.frobeniusPow (ZMod 2) F
        (Nat.gcd (Module.finrank (ZMod 2) F) r)) η = 1) :
    ∃ u₀ : Fˣ, (u₀ : F) ^ (2 ^ r - 1) = η := by
  let _ := Fintype.ofFinite F
  classical
  let n := Module.finrank (ZMod 2) F
  let d := Nat.gcd n r
  let K_r := IntermediateField.frobeniusPow (ZMod 2) F d
  obtain ⟨y, hy⟩ := (FiniteField.norm_eq_one_iff_exists_units_pow_natCard_sub_one η).mp hnorm
  have hcardK : Nat.card K_r = 2 ^ d := by
    rw [IntermediateField.natCard_frobeniusPow_of_dvd (Nat.gcd_dvd_left n r), Nat.card_zmod]
  rw [hcardK] at hy
  have hy_unit : y ^ (2 ^ d - 1) = Units.mk0 η hη0 := Units.ext hy
  have hg : Nat.gcd (2 ^ n - 1) (2 ^ r - 1) = 2 ^ d - 1 :=
    Nat.pow_sub_one_gcd_pow_sub_one 2 n r
  have hbez := Nat.gcd_eq_gcd_ab (2 ^ n - 1) (2 ^ r - 1)
  rw [hg] at hbez
  let α := Nat.gcdA (2 ^ n - 1) (2 ^ r - 1)
  let β := Nat.gcdB (2 ^ n - 1) (2 ^ r - 1)
  have hcard_units : Fintype.card Fˣ = 2 ^ n - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units,
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F), Nat.card_zmod]
  have hy_ord : y ^ (2 ^ n - 1) = 1 := by
    rw [← hcard_units]
    exact pow_card_eq_one
  refine ⟨y ^ β, ?_⟩
  have hunit_eq : (y ^ β) ^ (2 ^ r - 1) = Units.mk0 η hη0 := by
    calc
      (y ^ β) ^ (2 ^ r - 1)
          = (y ^ (2 ^ n - 1)) ^ α * (y ^ β) ^ (2 ^ r - 1) := by
            rw [hy_ord, one_zpow, one_mul]
      _ = y ^ ((2 ^ n - 1 : ℕ) * α) * y ^ ((2 ^ r - 1 : ℕ) * β) := by
            rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (y ^ β), ← zpow_mul, mul_comm β]
      _ = y ^ ((2 ^ n - 1 : ℕ) * α + (2 ^ r - 1 : ℕ) * β) := (zpow_add y _ _).symm
      _ = y ^ ((2 ^ d - 1 : ℕ) : ℤ) := by rw [← hbez]
      _ = y ^ (2 ^ d - 1) := zpow_natCast y _
      _ = Units.mk0 η hη0 := hy_unit
  exact congrArg Units.val hunit_eq

private lemma finrank_twistedCoeffSubmodule_of_norm_eq_one {F : Type*} [Field F] [Finite F]
    [CharP F 2] [Algebra (ZMod 2) F] {r : ℕ} {η : F} (hη0 : η ≠ 0)
    (hnorm : Algebra.norm
      (IntermediateField.frobeniusPow (ZMod 2) F
        (Nat.gcd (Module.finrank (ZMod 2) F) r)) η = 1) :
    Module.finrank (ZMod 2) (twistedCoeffSubmodule F η r) =
      Nat.gcd (Module.finrank (ZMod 2) F) r := by
  let n := Module.finrank (ZMod 2) F
  let d := Nat.gcd n r
  let K_r := IntermediateField.frobeniusPow (ZMod 2) F d
  obtain ⟨u₀, hu₀⟩ := exists_unit_pow_two_pow_sub_one_of_norm_eq_one hη0 hnorm
  have hr_pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hu₀_frob : (u₀ : F) ^ (2 ^ r) = η * (u₀ : F) := by
    calc
      (u₀ : F) ^ (2 ^ r) = (u₀ : F) ^ ((2 ^ r - 1) + 1) := by rw [Nat.sub_add_cancel hr_pos]
      _ = (u₀ : F) ^ (2 ^ r - 1) * (u₀ : F) := pow_succ _ _
      _ = η * (u₀ : F) := by rw [hu₀]
  let e : K_r ≃ₗ[ZMod 2] twistedCoeffSubmodule F η r :=
    { toFun := fun v ↦
        ⟨(u₀ : F) * (v : F), by
          change ((u₀ : F) * (v : F)) ^ (2 ^ r) = η * ((u₀ : F) * (v : F))
          have hv : (v : F) ^ (2 ^ r) = (v : F) := by
            have hv' : (v : F) ∈ IntermediateField.frobeniusPow (ZMod 2) F r := by
              rw [IntermediateField.frobeniusPow_eq_gcd, Nat.gcd_comm]
              exact v.2
            rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod] at hv'
            exact hv'
          rw [mul_pow, hu₀_frob, hv, mul_assoc]⟩
      invFun := fun u ↦
        ⟨((u₀⁻¹ : Fˣ) : F) * (u : F), by
          have hv' : (((u₀⁻¹ : Fˣ) : F) * (u : F)) ^ (2 ^ r) =
              ((u₀⁻¹ : Fˣ) : F) * (u : F) := by
            have hu_eq : (u : F) ^ (2 ^ r) = η * (u : F) := u.2
            have hu₀_inv : ((u₀⁻¹ : Fˣ) : F) ^ (2 ^ r) * (u₀ : F) ^ (2 ^ r) = 1 := by
              rw [← mul_pow]
              simp
            apply mul_left_cancel₀ (a := (u₀ : F) ^ (2 ^ r)) (pow_ne_zero _ u₀.ne_zero)
            calc
              (u₀ : F) ^ (2 ^ r) * (((u₀⁻¹ : Fˣ) : F) * (u : F)) ^ (2 ^ r)
                  = ((u₀ : F) ^ (2 ^ r) * ((u₀⁻¹ : Fˣ) : F) ^ (2 ^ r)) * (u : F) ^ (2 ^ r) := by
                    rw [mul_pow, mul_assoc]
              _ = 1 * (u : F) ^ (2 ^ r) := by
                    rw [mul_comm ((u₀ : F) ^ (2 ^ r)), hu₀_inv]
              _ = η * (u : F) := by rw [one_mul, hu_eq]
              _ = (η * (u₀ : F)) * (((u₀⁻¹ : Fˣ) : F) * (u : F)) := by
                    rw [mul_assoc, ← mul_assoc (u₀ : F), Units.mul_inv, one_mul]
              _ = (u₀ : F) ^ (2 ^ r) * (((u₀⁻¹ : Fˣ) : F) * (u : F)) := by rw [hu₀_frob]
          have hv_mem : ((u₀⁻¹ : Fˣ) : F) * (u : F) ∈
              IntermediateField.frobeniusPow (ZMod 2) F r := by
            rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod]
            exact hv'
          rwa [IntermediateField.frobeniusPow_eq_gcd, Nat.gcd_comm] at hv_mem⟩
      left_inv := fun v ↦ by
        ext
        simp
      right_inv := fun u ↦ by
        ext
        simp
      map_add' := fun v₁ v₂ ↦ by
        ext
        simp [mul_add]
      map_smul' := fun c v ↦ by
        ext
        simp [Algebra.smul_def]
        ring }
  rw [← e.finrank_eq, IntermediateField.finrank_frobeniusPow_of_dvd (Nat.gcd_dvd_left n r)]

private lemma finrank_twistedCoeffSubmodule_of_norm_ne_one {F : Type*} [Field F] [Finite F]
    [CharP F 2] [Algebra (ZMod 2) F] {r : ℕ} {η : F}
    (hnorm : Algebra.norm
      (IntermediateField.frobeniusPow (ZMod 2) F
        (Nat.gcd (Module.finrank (ZMod 2) F) r)) η ≠ 1) :
    Module.finrank (ZMod 2) (twistedCoeffSubmodule F η r) = 0 := by
  let n := Module.finrank (ZMod 2) F
  let d := Nat.gcd n r
  let K_r := IntermediateField.frobeniusPow (ZMod 2) F d
  have hsub : Subsingleton (twistedCoeffSubmodule F η r) := by
    refine ⟨fun u₁ u₂ ↦ ?_⟩
    suffices hzero : ∀ u : twistedCoeffSubmodule F η r, u = 0 by
      rw [hzero u₁, hzero u₂]
    intro u
    by_contra hu0
    have hu_ne : (u : F) ≠ 0 := fun h ↦ hu0 (Subtype.ext h)
    have hr_pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hu_pow : (u : F) ^ (2 ^ r - 1) = η := by
      apply mul_right_cancel₀ hu_ne
      rw [← pow_succ _ _, Nat.sub_add_cancel hr_pos]
      exact u.2
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_right n r
    have hpow_dvd : 2 ^ d - 1 ∣ 2 ^ r - 1 := by
      rw [hk, pow_mul]
      simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (2 ^ d) 1 k
    obtain ⟨m, hm⟩ := hpow_dvd
    let u₀ : Fˣ := Units.mk0 (u : F) hu_ne
    have hcardK : Nat.card K_r = 2 ^ d := by
      rw [IntermediateField.natCard_frobeniusPow_of_dvd (Nat.gcd_dvd_left n r), Nat.card_zmod]
    have hnorm1 : Algebra.norm K_r η = 1 := by
      rw [FiniteField.norm_eq_one_iff_exists_units_pow_natCard_sub_one]
      refine ⟨u₀ ^ m, ?_⟩
      rw [hcardK]
      change ((u : F) ^ m) ^ (2 ^ d - 1) = η
      rw [← pow_mul, mul_comm, ← hm, hu_pow]
    exact hnorm hnorm1
  exact Module.finrank_zero_of_subsingleton

private lemma card_fin_dvd_eq_div {n e : ℕ} (he_pos : 0 < e) (he_dvd : e ∣ n) :
    (Finset.univ.filter (fun i : Fin n ↦ e ∣ i.val)).card = n / e := by
  let q := n / e
  have hnq : e * q = n := Nat.mul_div_cancel' he_dvd
  let f : Fin q → {i : Fin n // e ∣ i.val} :=
    fun j ↦ ⟨⟨e * j.val, by
      calc
        e * j.val < e * q := Nat.mul_lt_mul_of_pos_left j.isLt he_pos
        _ = n := hnq⟩, dvd_mul_right e j.val⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun j₁ j₂ h ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · have hval : e * j₁.val = e * j₂.val := congrArg (fun x ↦ x.1.val) h
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left he_pos hval)
    · refine ⟨⟨i.val / e, Nat.div_lt_of_lt_mul (hnq.symm ▸ i.isLt)⟩, ?_⟩
      ext
      exact Nat.mul_div_cancel' hi
  rw [← Fintype.card_subtype, ← Fintype.card_of_bijective hbij, Fintype.card_fin]

/-- Dimension of the centralizer of a twisted semilinear candidate `T_{a,r} = M_a \sigma^r`
(`\label{lem:twisted-centralizer}`, Lemma 19): for `1 \le r < n`,
`\dim_{\mathbb{F}_2} Z(T_{a,r}) = n d_r / e_{a,r}` where `d_r = \gcd(n, r)` and
`e_{a,r} = [\mathbb{F}_2(N_{F/\mathbb{F}_{2^{d_r}}}(a)) : \mathbb{F}_2]`. -/
theorem finrank_centralizerAlgebra_semilinearCand {F : Type*} [Field F] [Finite F]
    [CharP F 2] [Algebra (ZMod 2) F] (a : Fˣ) (r : ℕ) (_hr1 : 1 ≤ r)
    (_hr2 : r < Module.finrank (ZMod 2) F) :
    Module.finrank (ZMod 2) (centralizerAlgebra (semilinearCand a r)) =
      Module.finrank (ZMod 2) F * Nat.gcd (Module.finrank (ZMod 2) F) r /
        candNormDegree a r := by
  let n := Module.finrank (ZMod 2) F
  let d := Nat.gcd n r
  let e := candNormDegree a r
  rw [(centralizerAlgebraSemilinearEquiv a r).finrank_eq, Module.finrank_pi_fintype]
  have hterm : ∀ i : Fin n,
      Module.finrank (ZMod 2) (twistedCoeffSubmodule F ((a : F) ^ (2 ^ i.val - 1)) r) =
        (if e ∣ i.val then 1 else 0) * d := by
    intro i
    by_cases hdvd : e ∣ i.val
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hdvd).elim), one_mul]
      have hnorm := (norm_pow_two_pow_sub_one_eq_one_iff_candNormDegree_dvd a r i).mpr hdvd
      exact finrank_twistedCoeffSubmodule_of_norm_eq_one (pow_ne_zero _ a.ne_zero) hnorm
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hdvd h).elim), zero_mul]
      have hnorm : Algebra.norm (IntermediateField.frobeniusPow (ZMod 2) F d)
          ((a : F) ^ (2 ^ i.val - 1)) ≠ 1 :=
        fun h ↦ hdvd ((norm_pow_two_pow_sub_one_eq_one_iff_candNormDegree_dvd a r i).mp h)
      exact finrank_twistedCoeffSubmodule_of_norm_ne_one hnorm
  simp_rw [hterm]
  rw [← Finset.sum_mul, Finset.sum_boole, Nat.cast_id]
  have he_dvd_n : e ∣ n := candNormDegree_dvd_finrank a r
  have hcard := card_fin_dvd_eq_div (n := n) (e := e) Module.finrank_pos he_dvd_n
  rw [hcard, Nat.div_mul_right_comm he_dvd_n d]

/-- Unified centralizer dimension formula (`\label{eq6}`): for every `a \in F^\times` and
`0 \le r < n`, `\dim_{\mathbb{F}_2} Z(T_{a,r}) = n d_r / e_{a,r}`. -/
theorem finrank_centralizerAlgebra_semilinearCand_unified {F : Type*} [Field F] [Finite F]
    [CharP F 2] [Algebra (ZMod 2) F] (a : Fˣ) (r : ℕ)
    (hr : r < Module.finrank (ZMod 2) F) :
    Module.finrank (ZMod 2) (centralizerAlgebra (semilinearCand a r)) =
      Module.finrank (ZMod 2) F * Nat.gcd (Module.finrank (ZMod 2) F) r /
        candNormDegree a r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · have hcand : semilinearCand a 0 = mulLinearEquiv a := by
      ext x
      simp
    rw [hcand, finrank_centralizerAlgebra_mulLinearEquiv, Nat.gcd_zero_right,
      candNormDegree_zero, sq]
  · exact finrank_centralizerAlgebra_semilinearCand a r hr1 hr

/-- Unified group centralizer cardinality bound `|C_G(T_{a,r})| \le 2^{n d_r / e_{a,r}}` for every
`a \in F^\times` and `0 \le r < n`. -/
theorem natCard_groupCentralizer_semilinearCand_le {F : Type*} [Field F] [Finite F]
    [CharP F 2] [Algebra (ZMod 2) F] (a : Fˣ) (r : ℕ)
    (hr : r < Module.finrank (ZMod 2) F) :
    Nat.card {C : F ≃ₗ[ZMod 2] F // C * semilinearCand a r = semilinearCand a r * C} ≤
      2 ^ (Module.finrank (ZMod 2) F * Nat.gcd (Module.finrank (ZMod 2) F) r /
        candNormDegree a r) := by
  rw [← finrank_centralizerAlgebra_semilinearCand_unified a r hr]
  exact natCard_groupCentralizer_le_two_pow (semilinearCand a r)

end TwistedCentralizer

end Papers.arxiv_2609_13644
