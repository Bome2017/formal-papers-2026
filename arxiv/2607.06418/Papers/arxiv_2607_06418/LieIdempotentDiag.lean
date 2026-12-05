module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, "Lie and Jordan
   Isomorphisms of Algebras of Triangular Matrices over Associative Rings", arXiv:2607.06418,
   https://arxiv.org/abs/2607.06418v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06418.CornerTransport
public import Papers.arxiv_2607_06418.MatrixReductions

import Mathlib.Tactic.Ring

/-!
# Idempotent Diagonalization for Lie Isomorphisms (`arXiv:2607.06418`, §3, Lemma 1)

Formalizes the quotient Lie algebra helpers and Lemma 1 of `arXiv:2607.06418`:
for $n \ge 3$ and a $\Phi$-Lie algebra isomorphism
$\varphi : T(R)^{(-)} / (\Phi \cdot I_R) \simeqₗ[\Phi] T(S)^{(-)} / (\Phi \cdot I_S)$, there
exists an idempotent $h \in \Phi$ such that $\varphi(e_{11}(1_R) + \Phi \cdot I_R)$ has a
representative $M \in T(S)$ with diagonal $\mathrm{diag}(h, 0, \dots, 0, h - 1)$.

## Main declarations

- `Papers.arxiv_2607_06418.lemma1_idempotent_diag`: diagonal normal form
  $\mathrm{diag}(h, 0, \dots, 0, h - 1)$ of $\varphi(e_{11}(1_R))$.

## Source correspondence

Corresponds to `Lie_and_Jordan_triang_matrices.tex`
(`arXiv:2607.06418`), Lemma 1 (lines 310–654).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06418

open Matrix TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

section LieQuotientHelpers

variable {Φ : Type*} [CommRing Φ] {n : ℕ} {R : Type*} [Ring R] [Algebra Φ R]
  {S : Type*} [Ring S] [Algebra Φ S]

lemma exists_mkLie (q : LieQuotient Φ n R) :
    ∃ M : upperTriangularAlg Φ n R, mkLie M = q := by
  induction q using Submodule.Quotient.induction_on with
  | H M => exact ⟨M, rfl⟩

lemma lie_eq_of_mkLie_lie_eq {U V : upperTriangularAlg Φ n R}
    (hU : U ∈ strictUpperIdeal Φ n R) (hV : V ∈ strictUpperIdeal Φ n R)
    (h : mkLie U = mkLie V) : U = V :=
  sub_eq_zero.mp ((mkLie_eq_zero_iff_eq_zero_of_mem_strictUpper (sub_mem hU hV)).mp
    (by rw [map_sub, h, sub_self]))

lemma strictUnit_neg (i j : Fin n) (hij : i < j) (a : R) :
    strictUnit (Φ := Φ) i j hij (-a) = -strictUnit i j hij a := by
  ext r s
  simp only [coe_strictUnit, Subalgebra.coe_neg, Matrix.neg_apply, Matrix.single_apply]
  split_ifs <;> simp

lemma strictUnit_sub (i j : Fin n) (hij : i < j) (a b : R) :
    strictUnit (Φ := Φ) i j hij (a - b) = strictUnit i j hij a - strictUnit i j hij b := by
  rw [sub_eq_add_neg, strictUnit_add, strictUnit_neg, ← sub_eq_add_neg]

lemma strictUnit_mem_strictUpperIdeal (i j : Fin n) (hij : i < j) (a : R) :
    strictUnit (Φ := Φ) i j hij a ∈ strictUpperIdeal Φ n R := by
  intro r
  rw [coe_strictUnit, Matrix.single_apply, ite_eq_right_iff]
  rintro ⟨rfl, h⟩
  exact absurd h hij.ne'

lemma strictUpperPow_le_strictUpperIdeal {k : ℕ} (hk : 1 ≤ k)
    {U : upperTriangularAlg Φ n R} (hU : U ∈ strictUpperPow Φ n R k) :
    U ∈ strictUpperIdeal Φ n R := fun i ↦ hU i i (by omega)

lemma lie_strictUnit_entry_gen (M : upperTriangularAlg Φ n S)
    (i j : Fin n) (hij : i < j) (b : S) :
    ((⁅M, strictUnit (Φ := Φ) i j hij b⁆ : upperTriangularAlg Φ n S) :
      Matrix (Fin n) (Fin n) S) i j =
      (M : Matrix (Fin n) (Fin n) S) i i * b - (M : Matrix (Fin n) (Fin n) S) j j * b ∧
    ∀ p q : Fin n, q.1 - p.1 ≤ j.1 - i.1 → (p, q) ≠ (i, j) →
      ((⁅M, strictUnit (Φ := Φ) i j hij b⁆ : upperTriangularAlg Φ n S) :
        Matrix (Fin n) (Fin n) S) p q = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [Ring.lie_def, Subalgebra.coe_sub, Matrix.sub_apply, strictUnit_mul_apply,
      mul_strictUnit_apply, ↓reduceIte]
    rcases diag_mem_range M j with ⟨c, hc⟩
    rw [← hc, Algebra.commutes c b]
  · intro p q hdiff hne
    have hij' : i.1 < j.1 := hij
    simp only [Ring.lie_def, Subalgebra.coe_sub, Matrix.sub_apply, mul_strictUnit_apply,
      strictUnit_mul_apply]
    have h1 : (if q = j then (M : Matrix (Fin n) (Fin n) S) p i * b else 0) = 0 := by
      split_ifs with hqj
      · subst hqj
        by_cases hpi : i < p
        · rw [isUpperTriangular_of_mem M hpi, zero_mul]
        · have hpi' : p.1 ≤ i.1 := not_lt.mp hpi
          have hip : p = i := Fin.ext (by omega)
          subst hip; exact absurd rfl hne
      · rfl
    have h2 : (if p = i then b * (M : Matrix (Fin n) (Fin n) S) j q else 0) = 0 := by
      split_ifs with hpi
      · subst hpi
        by_cases hjq : q < j
        · rw [isUpperTriangular_of_mem M hjq, mul_zero]
        · have hjq' : j.1 ≤ q.1 := not_lt.mp hjq
          have hqj : q = j := Fin.ext (by omega)
          subst hqj; exact absurd rfl hne
      · rfl
    rw [h1, h2, sub_zero]

private lemma lie_diag_part_strictUnit (M : upperTriangularAlg Φ n S)
    (i j : Fin n) (hij : i < j) (b : S) :
    ⁅M, strictUnit (Φ := Φ) i j hij b⁆ -
      strictUnit i j hij ((diagScalar M i - diagScalar M j) • b) ∈
      strictUpperPow Φ n S (j.1 - i.1 + 1) := by
  intro p q hpq
  rw [Subalgebra.coe_sub, Matrix.sub_apply, coe_strictUnit, Matrix.single_apply]
  split_ifs with hpi
  · rcases hpi with ⟨rfl, rfl⟩
    rw [(lie_strictUnit_entry M i j hij b).1, sub_smul, sub_self]
  · rw [sub_zero]
    have hne : (p, q) ≠ (i, j) := fun h ↦
      hpi ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
    exact (lie_strictUnit_entry M i j hij b).2 p q (by omega) hne

private lemma lie_lie_strictUnit_entry (M N : upperTriangularAlg Φ n S)
    (i j : Fin n) (hij : i < j) (b : S) :
    ((⁅N, ⁅M, strictUnit (Φ := Φ) i j hij b⁆⁆ : upperTriangularAlg Φ n S) :
      Matrix (Fin n) (Fin n) S) i j =
      ((diagScalar N i - diagScalar N j) * (diagScalar M i - diagScalar M j)) • b := by
  set cM := diagScalar M i - diagScalar M j
  set cN := diagScalar N i - diagScalar N j
  set R₁ := ⁅M, strictUnit (Φ := Φ) i j hij b⁆ - strictUnit i j hij (cM • b)
  have hR₁ : R₁ ∈ strictUpperPow Φ n S (j.1 - i.1 + 1) := lie_diag_part_strictUnit M i j hij b
  have hdecomp : ⁅M, strictUnit (Φ := Φ) i j hij b⁆ =
      strictUnit i j hij (cM • b) + R₁ := (add_sub_cancel _ _).symm
  rw [hdecomp, lie_add, Subalgebra.coe_add, Matrix.add_apply,
    (lie_strictUnit_entry N i j hij (cM • b)).1,
    lie_mem_strictUpperPow_left N hR₁ i j (by omega), add_zero, smul_smul, smul_smul,
    ← sub_smul, ← sub_mul]

lemma ad_pow_eq_zero_of_mem_strictUpperIdeal {U : upperTriangularAlg Φ n S}
    (hU : U ∈ strictUpperIdeal Φ n S) (X : upperTriangularAlg Φ n S) :
    ((LieAlgebra.ad Φ (upperTriangularAlg Φ n S) U) ^ n) X = 0 := by
  have hpow : ∀ m : ℕ, ((LieAlgebra.ad Φ (upperTriangularAlg Φ n S) U) ^ m) X ∈
      strictUpperPow Φ n S m := by
    intro m
    induction m with
    | zero => intro i j hij; exact isUpperTriangular_of_mem X (Fin.lt_def.mpr hij)
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
      have hU1 : U ∈ strictUpperPow Φ n S 1 :=
        (strictUpperPow_one (Φ := Φ) (n := n) (R := S)) ▸ hU
      have h1 : U * ((LieAlgebra.ad Φ (upperTriangularAlg Φ n S) U) ^ m) X ∈
          strictUpperPow Φ n S (m + 1) := by
        simpa [Nat.add_comm] using mul_mem_strictUpperPow hU1 ih
      have h2 : ((LieAlgebra.ad Φ (upperTriangularAlg Φ n S) U) ^ m) X * U ∈
          strictUpperPow Φ n S (m + 1) := mul_mem_strictUpperPow ih hU1
      exact sub_mem h1 h2
  exact eq_zero_of_mem_strictUpperPow_of_le le_rfl (hpow n)

private lemma sum_closed {α β : Type*} [AddCommMonoid β] (S : Finset α) (f : α → β)
    (P : β → Prop) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hf : ∀ x ∈ S, P (f x)) : P (∑ x ∈ S, f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using h0
  | insert a F ha ih =>
    rw [Finset.sum_insert ha]
    exact hadd _ _ (hf a (Finset.mem_insert_self a F))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma strictUpperPow_eq_sum_strictUnit (k : ℕ) (hk : 1 ≤ k) (U : upperTriangularAlg Φ n R)
    (hU : U ∈ strictUpperPow Φ n R k) :
    U = ∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.1 + k ≤ p.2.1)).attach,
      strictUnit p.1.1 p.1.2 (Fin.lt_def.mpr (by
        have := (Finset.mem_filter.mp p.2).2; omega))
        ((U : Matrix (Fin n) (Fin n) R) p.1.1 p.1.2) := by
  ext r s
  have hsum :
      ((∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.1 + k ≤ p.2.1)).attach,
        strictUnit (Φ := Φ) p.1.1 p.1.2 (Fin.lt_def.mpr (by
          have := (Finset.mem_filter.mp p.2).2; omega))
          ((U : Matrix (Fin n) (Fin n) R) p.1.1 p.1.2) : upperTriangularAlg Φ n R) :
        Matrix (Fin n) (Fin n) R) r s =
      ∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.1 + k ≤ p.2.1)).attach,
        (strictUnit (Φ := Φ) p.1.1 p.1.2 (Fin.lt_def.mpr (by
          have := (Finset.mem_filter.mp p.2).2; omega))
          ((U : Matrix (Fin n) (Fin n) R) p.1.1 p.1.2) : Matrix (Fin n) (Fin n) R) r s := by
    classical
    induction (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.1 + k ≤ p.2.1)).attach
      using Finset.induction_on with
    | empty => simp
    | insert a F ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Subalgebra.coe_add, Matrix.add_apply, ih]
  rw [hsum]
  by_cases hrs : r.1 + k ≤ s.1
  · rw [Finset.sum_eq_single ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs⟩⟩]
    · simp
    · intro p _ hp
      have hp' : p.1 ≠ (r, s) := fun h ↦ hp (Subtype.ext h)
      simp only [coe_strictUnit, Matrix.single_apply, ite_eq_right_iff, and_imp]
      rintro rfl rfl; exact absurd rfl hp'
    · intro hmem; exact absurd (Finset.mem_attach _ _) hmem
  · rw [hU r s (by omega), Finset.sum_eq_zero]
    intro p _
    have hle := (Finset.mem_filter.mp p.2).2
    simp only [coe_strictUnit, Matrix.single_apply, ite_eq_right_iff, and_imp]
    rintro rfl rfl; exact absurd hle hrs

/-- Predicate asserting that a quotient element $z \in T(R)^{(-)} / (\Phi \cdot I_R)$ is
represented by a strictly upper-triangular matrix in $\mathfrak{A}(R)$. -/
def isDerivedElem (z : LieQuotient Φ n R) : Prop :=
  ∃ U ∈ strictUpperIdeal Φ n R, mkLie U = z

lemma isDerivedElem_map (φ : LieQuotient Φ n R ≃ₗ⁅Φ⁆ LieQuotient Φ n S)
    {z : LieQuotient Φ n R} (hz : isDerivedElem z) :
    isDerivedElem (φ z) := by
  rcases hz with ⟨U, hU, rfl⟩
  rw [strictUpperPow_eq_sum_strictUnit 1 le_rfl U
    ((strictUpperPow_one (Φ := Φ) (n := n) (R := R)).symm ▸ hU), map_sum, map_sum]
  refine sum_closed _ _ isDerivedElem ⟨0, zero_mem _, map_zero _⟩
    (fun _ _ ⟨U₁, hU₁, h1⟩ ⟨U₂, hU₂, h2⟩ ↦ ⟨U₁ + U₂, add_mem hU₁ hU₂, by rw [map_add, h1, h2]⟩)
    fun p _ ↦ ?_
  have hij : p.1.1 < p.1.2 := Fin.lt_def.mpr (by have := (Finset.mem_filter.mp p.2).2; omega)
  have hbr : strictUnit (Φ := Φ) p.1.1 p.1.2 hij
      ((U : Matrix (Fin n) (Fin n) R) p.1.1 p.1.2) =
      ⁅diagUnit (Φ := Φ) (R := R) p.1.1 (1 : Φ), strictUnit p.1.1 p.1.2 hij
        ((U : Matrix (Fin n) (Fin n) R) p.1.1 p.1.2)⁆ := by
    rw [lie_diagUnit_strictUnit]; simp [hij.ne]
  rw [hbr, LieHom.map_lie, LieEquiv.map_lie]
  obtain ⟨A, hA⟩ := exists_mkLie (φ (mkLie (diagUnit (Φ := Φ) (R := R) p.1.1 (1 : Φ))))
  obtain ⟨B, hB⟩ := exists_mkLie (φ (mkLie (strictUnit (Φ := Φ) p.1.1 p.1.2 hij
    ((U : Matrix (Fin n) (Fin n) R) p.1.1 p.1.2))))
  rw [← hA, ← hB, ← LieHom.map_lie]
  exact ⟨⁅A, B⁆, lie_mem_strictUpperIdeal A B, rfl⟩

/-- Predicate asserting that a quotient element $z \in T(R)^{(-)} / (\Phi \cdot I_R)$ is
represented by a matrix in the filtration ideal $\mathfrak{A}(R)^k$. -/
def isStrictUpperPowElem (k : ℕ) (z : LieQuotient Φ n R) : Prop :=
  ∃ U ∈ strictUpperPow Φ n R k, mkLie U = z

lemma isStrictUpperPowElem_map (φ : LieQuotient Φ n R ≃ₗ⁅Φ⁆ LieQuotient Φ n S)
    {k : ℕ} (hk : 1 ≤ k) {z : LieQuotient Φ n R} (hz : isStrictUpperPowElem k z) :
    isStrictUpperPowElem k (φ z) := by
  induction k, hk using Nat.le_induction generalizing z with
  | base =>
    rcases hz with ⟨U, hU, rfl⟩
    obtain ⟨V, hV, hV_eq⟩ := isDerivedElem_map φ
      ⟨U, (strictUpperPow_one (Φ := Φ) (n := n) (R := R)) ▸ hU, rfl⟩
    exact ⟨V, (strictUpperPow_one (Φ := Φ) (n := n) (R := S)).symm ▸ hV, hV_eq⟩
  | succ m hm ih =>
    rcases hz with ⟨U, hU, rfl⟩
    rw [strictUpperPow_eq_sum_strictUnit (m + 1) (by omega) U hU, map_sum, map_sum]
    refine sum_closed _ _ (isStrictUpperPowElem (m + 1)) ⟨0, zero_mem _, map_zero _⟩
      (fun _ _ ⟨U₁, hU₁, h1⟩ ⟨U₂, hU₂, h2⟩ ↦ ⟨U₁ + U₂, add_mem hU₁ hU₂, by rw [map_add, h1, h2]⟩)
      fun p _ ↦ ?_
    have hle := (Finset.mem_filter.mp p.2).2
    have hij : p.1.1 < p.1.2 := Fin.lt_def.mpr (by omega)
    let mid : Fin n := ⟨p.1.1 + 1, by omega⟩
    have him : p.1.1 < mid := by simp only [Fin.lt_def, mid]; omega
    have hmj : mid < p.1.2 := by simp only [Fin.lt_def, mid]; omega
    have hbr : strictUnit (Φ := Φ) p.1.1 p.1.2 hij
        ((U : Matrix (Fin n) (Fin n) R) p.1.1 p.1.2) =
        ⁅strictUnit (Φ := Φ) p.1.1 mid him (1 : R),
          strictUnit (Φ := Φ) mid p.1.2 hmj
            ((U : Matrix (Fin n) (Fin n) R) p.1.1 p.1.2)⁆ := by
      rw [lie_strictUnit_strictUnit]
      have hji : p.1.2 ≠ p.1.1 := hij.ne'
      simp [hji]
    rw [hbr, LieHom.map_lie, LieEquiv.map_lie]
    obtain ⟨A, hA, hA_eq⟩ := isDerivedElem_map φ ⟨_, strictUnit_mem_strictUpperIdeal _ _ _ _, rfl⟩
    obtain ⟨B, hB, hB_eq⟩ := ih ⟨_, strictUnit_mem_strictUpperPow mid p.1.2 hmj
      (by dsimp [mid]; omega) _, rfl⟩
    rw [← hA_eq, ← hB_eq, ← LieHom.map_lie]
    have hA1 : A ∈ strictUpperPow Φ n S 1 :=
      (strictUpperPow_one (Φ := Φ) (n := n) (R := S)).symm ▸ hA
    have h1 : A * B ∈ strictUpperPow Φ n S (m + 1) := by
      simpa [Nat.add_comm] using mul_mem_strictUpperPow hA1 hB
    have h2 : B * A ∈ strictUpperPow Φ n S (m + 1) := mul_mem_strictUpperPow hB hA1
    exact ⟨⁅A, B⁆, sub_mem h1 h2, rfl⟩

private def isDerivedCenter (z : LieQuotient Φ n R) : Prop :=
  isDerivedElem z ∧ ∀ w : LieQuotient Φ n R, isDerivedElem w → ⁅z, w⁆ = 0

private lemma isDerivedCenter_map (φ : LieQuotient Φ n R ≃ₗ⁅Φ⁆ LieQuotient Φ n S)
    {z : LieQuotient Φ n R} (hz : isDerivedCenter z) :
    isDerivedCenter (φ z) := by
  refine ⟨isDerivedElem_map φ hz.1, fun w hw ↦ ?_⟩
  have h1 := congrArg φ (hz.2 (φ.symm w) (isDerivedElem_map φ.symm hw))
  rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply, map_zero] at h1
  exact h1

private lemma isDerivedCenter_iff (hn : 3 ≤ n) (z : LieQuotient Φ n R) :
    isDerivedCenter z ↔
      ∃ a : R, mkLie (strictUnit ⟨0, by omega⟩ ⟨n - 1, by omega⟩
        (by simp only [Fin.lt_def]; omega) a) = z := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let iₙ : Fin n := ⟨n - 1, by omega⟩
  have h0n : i₀ < iₙ := by simp only [Fin.lt_def, i₀, iₙ]; omega
  constructor
  · rintro ⟨⟨U, hU, rfl⟩, hcomm⟩
    have hUzero : ∀ i j : Fin n, i < j → (i, j) ≠ (i₀, iₙ) →
        (U : Matrix (Fin n) (Fin n) R) i j = 0 := by
      intro i j hij hne
      by_cases hi0 : 0 < i.1
      · have hi0' : i₀ < i := by dsimp [i₀]; exact Fin.lt_def.mpr hi0
        have hlie0 : ⁅U, strictUnit (Φ := Φ) i₀ i hi0' (1 : R)⁆ = 0 :=
          lie_eq_of_mkLie_lie_eq (lie_mem_strictUpperIdeal _ _) (zero_mem _)
            (by rw [map_zero]; exact hcomm _ ⟨_, strictUnit_mem_strictUpperIdeal _ _ _ _, rfl⟩)
        have hent := congrFun (congrFun (congrArg Subtype.val hlie0) i₀) j
        simp only [Ring.lie_def, Subalgebra.coe_sub, Matrix.sub_apply, mul_strictUnit_apply,
          strictUnit_mul_apply, ZeroMemClass.coe_zero, Matrix.zero_apply, one_mul,
          hij.ne', ↓reduceIte, zero_sub, neg_eq_zero] at hent
        exact hent
      · have hi_eq : i = i₀ := Fin.ext (by dsimp [i₀]; omega)
        have hjn : j < iₙ := by
          rw [Fin.lt_def]; dsimp [iₙ]
          by_contra hge
          exact hne (Prod.ext hi_eq (Fin.ext (show j.1 = n - 1 by omega)))
        have hlie0 : ⁅U, strictUnit (Φ := Φ) j iₙ hjn (1 : R)⁆ = 0 :=
          lie_eq_of_mkLie_lie_eq (lie_mem_strictUpperIdeal _ _) (zero_mem _)
            (by rw [map_zero]; exact hcomm _ ⟨_, strictUnit_mem_strictUpperIdeal _ _ _ _, rfl⟩)
        have hent := congrFun (congrFun (congrArg Subtype.val hlie0) i) iₙ
        simp only [Ring.lie_def, Subalgebra.coe_sub, Matrix.sub_apply, mul_strictUnit_apply,
          strictUnit_mul_apply, ZeroMemClass.coe_zero, Matrix.zero_apply, mul_one, ↓reduceIte,
          hij.ne, sub_zero] at hent
        exact hent
    refine ⟨(U : Matrix (Fin n) (Fin n) R) i₀ iₙ, congrArg mkLie ?_⟩
    ext r s
    rcases lt_trichotomy r s with hrs | rfl | hsr
    · by_cases h0n' : r = i₀ ∧ s = iₙ
      · rcases h0n' with ⟨rfl, rfl⟩
        rw [coe_strictUnit, Matrix.single_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h)]
      · have hne : (r, s) ≠ (i₀, iₙ) := fun h ↦ h0n' ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        rw [hUzero r s hrs hne, coe_strictUnit, Matrix.single_apply, ite_eq_right_iff]
        rintro ⟨rfl, rfl⟩; exact absurd ⟨rfl, rfl⟩ h0n'
    · rw [hU r, coe_strictUnit, Matrix.single_apply, ite_eq_right_iff]
      rintro ⟨rfl, h⟩; exact absurd h h0n.ne'
    · rw [isUpperTriangular_of_mem U hsr, coe_strictUnit, Matrix.single_apply, ite_eq_right_iff]
      rintro ⟨rfl, rfl⟩; exact absurd (h0n.trans hsr) (lt_irrefl _)
  · rintro ⟨a, rfl⟩
    refine ⟨⟨_, strictUnit_mem_strictUpperIdeal _ _ _ _, rfl⟩, ?_⟩
    rintro w ⟨U, hU, rfl⟩
    change mkLie ⁅strictUnit (Φ := Φ) i₀ iₙ h0n a, U⁆ = 0
    have h1 : strictUnit (Φ := Φ) i₀ iₙ h0n a ∈ strictUpperPow Φ n R (n - 1) :=
      strictUnit_mem_strictUpperPow i₀ iₙ h0n (by simp [i₀, iₙ]) a
    have h2 : U ∈ strictUpperPow Φ n R 1 :=
      (strictUpperPow_one (Φ := Φ) (n := n) (R := R)).symm ▸ hU
    rw [Ring.lie_def,
      eq_zero_of_mem_strictUpperPow_of_le (by omega) (mul_mem_strictUpperPow h1 h2),
      eq_zero_of_mem_strictUpperPow_of_le (by omega) (mul_mem_strictUpperPow h2 h1),
      sub_zero, map_zero]

/-- Descend a Lie algebra isomorphism $T(A)^{(-)} \simeqₗ[\Phi] T(B)^{(-)}$ preserving the
scalar center ideal to the quotient
$T(A)^{(-)} / (\Phi \cdot I_A) \simeqₗ[\Phi] T(B)^{(-)} / (\Phi \cdot I_B)$. -/
def lieQuotientEquivOfEquiv {A B : Type*} [Ring A] [Algebra Φ A] [Ring B] [Algebra Φ B]
    (f : upperTriangularAlg Φ n A ≃ₗ⁅Φ⁆ upperTriangularAlg Φ n B)
    (hmap : ∀ M : upperTriangularAlg Φ n A,
      M ∈ scalarCenterIdeal Φ n A ↔ f M ∈ scalarCenterIdeal Φ n B) :
    LieQuotient Φ n A ≃ₗ⁅Φ⁆ LieQuotient Φ n B :=
  have hAB : scalarCenterIdeal Φ n A ≤
      ((mkLie (Φ := Φ) (n := n) (R := B)).comp f.toLieHom).ker := fun M hM ↦ by
    change mkLie (f M) = 0
    exact mkLie_eq_zero_iff.mpr ((hmap M).mp hM)
  have hBA : scalarCenterIdeal Φ n B ≤
      ((mkLie (Φ := Φ) (n := n) (R := A)).comp f.symm.toLieHom).ker := fun N hN ↦ by
    change mkLie (f.symm N) = 0
    rw [mkLie_eq_zero_iff, hmap, LieEquiv.apply_symm_apply]
    exact hN
  { toLieHom := LieIdeal.liftQ (scalarCenterIdeal Φ n A)
      ((mkLie (Φ := Φ) (n := n) (R := B)).comp f.toLieHom) hAB
    invFun := LieIdeal.liftQ (scalarCenterIdeal Φ n B)
      ((mkLie (Φ := Φ) (n := n) (R := A)).comp f.symm.toLieHom) hBA
    left_inv := fun q ↦ by
      induction q using Submodule.Quotient.induction_on with
      | H M =>
        have h1 : (scalarCenterIdeal Φ n A).liftQ
            ((mkLie (Φ := Φ) (n := n) (R := B)).comp f.toLieHom) hAB (mkLie M) = mkLie (f M) :=
          LieIdeal.liftQ_apply (scalarCenterIdeal Φ n A) _ hAB M
        have h2 : (scalarCenterIdeal Φ n B).liftQ
            ((mkLie (Φ := Φ) (n := n) (R := A)).comp f.symm.toLieHom) hBA (mkLie (f M)) =
            mkLie (f.symm (f M)) :=
          LieIdeal.liftQ_apply (scalarCenterIdeal Φ n B) _ hBA (f M)
        exact (congrArg _ h1).trans (h2.trans (congrArg mkLie (LieEquiv.symm_apply_apply f M)))
    right_inv := fun q ↦ by
      induction q using Submodule.Quotient.induction_on with
      | H N =>
        have h1 : (scalarCenterIdeal Φ n B).liftQ
            ((mkLie (Φ := Φ) (n := n) (R := A)).comp f.symm.toLieHom) hBA (mkLie N) =
            mkLie (f.symm N) :=
          LieIdeal.liftQ_apply (scalarCenterIdeal Φ n B) _ hBA N
        have h2 : (scalarCenterIdeal Φ n A).liftQ
            ((mkLie (Φ := Φ) (n := n) (R := B)).comp f.toLieHom) hAB (mkLie (f.symm N)) =
            mkLie (f (f.symm N)) :=
          LieIdeal.liftQ_apply (scalarCenterIdeal Φ n A) _ hAB (f.symm N)
        exact (congrArg _ h1).trans (h2.trans (congrArg mkLie (LieEquiv.apply_symm_apply f N))) }

/-- Lie quotient automorphism induced by conjugation with an upper-unitriangular matrix
$g \in UT(n, S)$. -/
def conjLieQuotient (g : TauCeti.upperUnitriangularGroup (Fin n) S) :
    LieQuotient Φ n S ≃ₗ⁅Φ⁆ LieQuotient Φ n S :=
  let e := conjUnitriangular (Φ := Φ) g
  let f : upperTriangularAlg Φ n S ≃ₗ⁅Φ⁆ upperTriangularAlg Φ n S :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := fun c M ↦ map_smul e c M
      map_lie' := fun {A B} ↦ by
        change e (A * B - B * A) = e A * e B - e B * e A
        rw [map_sub, map_mul, map_mul] }
  lieQuotientEquivOfEquiv f fun M ↦ by
    simp only [mem_scalarCenterIdeal_iff]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, (AlgEquiv.commutes e c).symm⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, e.injective ((AlgEquiv.commutes e c).trans hc)⟩

lemma conjLieQuotient_mkLie (g : TauCeti.upperUnitriangularGroup (Fin n) S)
    (M : upperTriangularAlg Φ n S) :
    conjLieQuotient g (mkLie M) = mkLie (conjUnitriangular (Φ := Φ) g M) :=
  LieIdeal.liftQ_apply (scalarCenterIdeal Φ n S) _ _ M

lemma conjLieQuotient_mul (g₁ g₂ : TauCeti.upperUnitriangularGroup (Fin n) S)
    (q : LieQuotient Φ n S) :
    conjLieQuotient (g₁ * g₂) q = conjLieQuotient g₁ (conjLieQuotient g₂ q) := by
  induction q using Submodule.Quotient.induction_on with
  | H M =>
    change conjLieQuotient (g₁ * g₂) (mkLie M) = conjLieQuotient g₁ (conjLieQuotient g₂ (mkLie M))
    rw [conjLieQuotient_mkLie, conjLieQuotient_mkLie, conjLieQuotient_mkLie,
      conjUnitriangular_mul, AlgEquiv.trans_apply]

/-- Lie quotient automorphism induced by conjugation with an invertible diagonal matrix
$\mathrm{diag}(u_1, \dots, u_n) \in \mathrm{Diag}(S^\times)$. -/
def conjDiagLieQuotient (u : Fin n → Sˣ) :
    LieQuotient Φ n S ≃ₗ⁅Φ⁆ LieQuotient Φ n S :=
  let e := conjDiagUnits (Φ := Φ) u
  let f : upperTriangularAlg Φ n S ≃ₗ⁅Φ⁆ upperTriangularAlg Φ n S :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := fun c M ↦ map_smul e c M
      map_lie' := fun {A B} ↦ by
        change e (A * B - B * A) = e A * e B - e B * e A
        rw [map_sub, map_mul, map_mul] }
  lieQuotientEquivOfEquiv f fun M ↦ by
    simp only [mem_scalarCenterIdeal_iff]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, (AlgEquiv.commutes e c).symm⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, e.injective ((AlgEquiv.commutes e c).trans hc)⟩

lemma conjDiagLieQuotient_mkLie (u : Fin n → Sˣ) (M : upperTriangularAlg Φ n S) :
    conjDiagLieQuotient u (mkLie M) = mkLie (conjDiagUnits (Φ := Φ) u M) :=
  LieIdeal.liftQ_apply (scalarCenterIdeal Φ n S) _ _ M

/-- Lie quotient isomorphism $T(S)^{(-)} / (\Phi \cdot I_S) \simeqₗ[\Phi]
T(S^{\mathrm{op}})^{(-)} / (\Phi \cdot I_{S^{\mathrm{op}}})$ induced by $-\tau_S$. -/
def antiTransposeLieEquiv :
    LieQuotient Φ n S ≃ₗ⁅Φ⁆ LieQuotient Φ n Sᵐᵒᵖ :=
  let f : upperTriangularAlg Φ n S ≃ₗ⁅Φ⁆ upperTriangularAlg Φ n Sᵐᵒᵖ :=
    { toFun := fun M ↦ -MulOpposite.unop (antiTranspose Φ n S M)
      invFun := fun N ↦ (antiTranspose Φ n S).symm (MulOpposite.op (-N))
      left_inv := fun M ↦ by simp
      right_inv := fun N ↦ by simp
      map_add' := fun A B ↦ by simp; abel
      map_smul' := fun c M ↦ by simp
      map_lie' := fun {A B} ↦ by
        simp only [Ring.lie_def, map_sub, map_mul, MulOpposite.unop_sub, MulOpposite.unop_mul]
        rw [neg_sub]
        simp only [neg_mul_neg] }
  lieQuotientEquivOfEquiv f fun M ↦ by
    simp only [mem_scalarCenterIdeal_iff]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨-c, ?_⟩
      change algebraMap Φ (upperTriangularAlg Φ n Sᵐᵒᵖ) (-c) =
        -MulOpposite.unop (antiTranspose Φ n S (algebraMap Φ (upperTriangularAlg Φ n S) c))
      rw [AlgEquiv.commutes (antiTranspose Φ n S) c, map_neg]
      rfl
    · rintro ⟨c, hc⟩
      have hc' := congrArg f.symm hc
      rw [LieEquiv.symm_apply_apply] at hc'
      refine ⟨-c, ?_⟩
      rw [← hc']
      symm
      change (antiTranspose Φ n S).symm
        (MulOpposite.op (-algebraMap Φ (upperTriangularAlg Φ n Sᵐᵒᵖ) c)) =
        algebraMap Φ (upperTriangularAlg Φ n S) (-c)
      rw [← map_neg (algebraMap Φ (upperTriangularAlg Φ n Sᵐᵒᵖ)) c]
      exact AlgEquiv.commutes (antiTranspose Φ n S).symm (-c)

lemma antiTransposeLieEquiv_mkLie (M : upperTriangularAlg Φ n S) :
    antiTransposeLieEquiv (mkLie M) = mkLie (-MulOpposite.unop (antiTranspose Φ n S M)) :=
  LieIdeal.liftQ_apply (scalarCenterIdeal Φ n S) _ _ M

lemma antiTransposeLieEquiv_symm_mkLie (N : upperTriangularAlg Φ n Sᵐᵒᵖ) :
    (antiTransposeLieEquiv (Φ := Φ) (n := n) (S := S)).symm (mkLie N) =
      mkLie ((antiTranspose Φ n S).symm (MulOpposite.op (-N))) :=
  LieIdeal.liftQ_apply (scalarCenterIdeal Φ n Sᵐᵒᵖ) _ _ N

end LieQuotientHelpers

section Lemma1

variable {Φ : Type*} [CommRing Φ] {n : ℕ} {R : Type*} [Ring R] [Algebra Φ R]
  {S : Type*} [Ring S] [Algebra Φ S]

private lemma ad_diagUnit0_idem (hn : 3 ≤ n) (X : upperTriangularAlg Φ n R) :
    ⁅diagUnit (R := R) (⟨0, by omega⟩ : Fin n) (1 : Φ),
      ⁅diagUnit (R := R) (⟨0, by omega⟩ : Fin n) (1 : Φ), X⁆⁆ =
      ⁅diagUnit (R := R) (⟨0, by omega⟩ : Fin n) (1 : Φ), X⁆ := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have h1 : ∀ (Y : upperTriangularAlg Φ n R) (r s : Fin n),
      ((⁅diagUnit (R := R) i₀ (1 : Φ), Y⁆ : upperTriangularAlg Φ n R) :
        Matrix (Fin n) (Fin n) R) r s =
        if r = i₀ ∧ s ≠ i₀ then (Y : Matrix (Fin n) (Fin n) R) i₀ s else 0 := by
    intro Y r s
    simp only [Ring.lie_def, Subalgebra.coe_sub, Matrix.sub_apply, diagUnit_mul_apply,
      mul_diagUnit_apply, one_smul]
    by_cases hr : r = i₀
    · subst r; by_cases hs : s = i₀ <;> simp [hs]
    · by_cases hs : s = i₀
      · have hlt : i₀ < r := Fin.lt_def.mpr (by
          have : r.1 ≠ 0 := fun h0 ↦ hr (Fin.ext h0)
          dsimp [i₀]; omega)
        rw [hs, isUpperTriangular_of_mem Y hlt]
        simp [hr]
      · simp [hr, hs]
  ext r s
  rw [h1 ⁅diagUnit (R := R) i₀ (1 : Φ), X⁆ r s, h1 X r s]
  by_cases hr : r = i₀
  · subst r
    by_cases hs : s = i₀
    · simp [hs]
    · simp [hs, h1 X i₀ s]
  · simp [hr]

private lemma ad_diagUnit0_derived_comm (hn : 3 ≤ n) (A B : upperTriangularAlg Φ n R) :
    ⁅⁅diagUnit (R := R) (⟨0, by omega⟩ : Fin n) (1 : Φ), A⁆,
      ⁅diagUnit (R := R) (⟨0, by omega⟩ : Fin n) (1 : Φ), B⁆⁆ = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have hrow : ∀ (X : upperTriangularAlg Φ n R) (r s : Fin n),
      ((⁅diagUnit (R := R) i₀ (1 : Φ), X⁆ : upperTriangularAlg Φ n R) :
        Matrix (Fin n) (Fin n) R) r s =
        if r = i₀ ∧ s ≠ i₀ then (X : Matrix (Fin n) (Fin n) R) i₀ s else 0 := by
    intro X r s
    simp only [Ring.lie_def, Subalgebra.coe_sub, Matrix.sub_apply, diagUnit_mul_apply,
      mul_diagUnit_apply, one_smul]
    by_cases hr : r = i₀
    · subst r; by_cases hs : s = i₀ <;> simp [hs]
    · by_cases hs : s = i₀
      · have hlt : i₀ < r := Fin.lt_def.mpr (by
          have : r.1 ≠ 0 := fun h0 ↦ hr (Fin.ext h0)
          dsimp [i₀]; omega)
        rw [hs, isUpperTriangular_of_mem X hlt]
        simp [hr]
      · simp [hr, hs]
  have hmul0 : ∀ X Y : upperTriangularAlg Φ n R,
      ⁅diagUnit (R := R) i₀ (1 : Φ), X⁆ * ⁅diagUnit (R := R) i₀ (1 : Φ), Y⁆ = 0 := by
    intro X Y
    ext r s
    rw [Subalgebra.coe_mul, Matrix.mul_apply, ZeroMemClass.coe_zero, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro l _
    rw [hrow X r l, hrow Y l s]
    split_ifs with h1 h2
    · exact absurd h2.1 h1.2
    · simp
    · simp
    · simp
  rw [Ring.lie_def, hmul0 A B, hmul0 B A, sub_self]

private lemma lm1_step1 [FaithfulSMul Φ S] (hn : 3 ≤ n)
    (φ : LieQuotient Φ n R ≃ₗ⁅Φ⁆ LieQuotient Φ n S)
    {M₀ : upperTriangularAlg Φ n S}
    (hM₀ : φ (mkLie (diagUnit ⟨0, by omega⟩ 1)) = mkLie M₀)
    {i j : Fin n} (hij : i < j) :
    IsIdempotentElem (diagScalar M₀ i - diagScalar M₀ j) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨X, hX⟩ := exists_mkLie (φ.symm (mkLie (strictUnit (Φ := Φ) i j hij (1 : S))))
  have hφX : φ (mkLie X) = mkLie (strictUnit (Φ := Φ) i j hij (1 : S)) := by
    rw [hX, LieEquiv.apply_symm_apply]
  have hidR : mkLie ⁅diagUnit (Φ := Φ) (R := R) i₀ (1 : Φ),
      ⁅diagUnit (Φ := Φ) (R := R) i₀ (1 : Φ), X⁆⁆ =
      mkLie ⁅diagUnit (Φ := Φ) (R := R) i₀ (1 : Φ), X⁆ :=
    congrArg mkLie (ad_diagUnit0_idem hn X)
  have hidS : mkLie ⁅M₀, ⁅M₀, strictUnit (Φ := Φ) i j hij (1 : S)⁆⁆ =
      mkLie ⁅M₀, strictUnit (Φ := Φ) i j hij (1 : S)⁆ := by
    have h1 := congrArg φ hidR
    simp only [i₀, LieHom.map_lie, LieEquiv.map_lie, hM₀, hφX] at h1
    exact h1
  have hmat : ⁅M₀, ⁅M₀, strictUnit (Φ := Φ) i j hij (1 : S)⁆⁆ =
      ⁅M₀, strictUnit (Φ := Φ) i j hij (1 : S)⁆ :=
    lie_eq_of_mkLie_lie_eq (lie_mem_strictUpperIdeal _ _) (lie_mem_strictUpperIdeal _ _) hidS
  have hent := congrFun (congrFun (congrArg Subtype.val hmat) i) j
  rw [lie_lie_strictUnit_entry, (lie_strictUnit_entry M₀ i j hij (1 : S)).1] at hent
  simp only [Algebra.smul_def, mul_one, ← map_sub] at hent
  exact FaithfulSMul.algebraMap_injective Φ S hent

private lemma lm1_step2 [FaithfulSMul Φ S] (hn : 3 ≤ n)
    (φ : LieQuotient Φ n R ≃ₗ⁅Φ⁆ LieQuotient Φ n S)
    {M₀ : upperTriangularAlg Φ n S}
    (hM₀ : φ (mkLie (diagUnit ⟨0, by omega⟩ 1)) = mkLie M₀) :
    diagScalar M₀ ⟨0, by omega⟩ - diagScalar M₀ ⟨n - 1, by omega⟩ = 1 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let iₙ : Fin n := ⟨n - 1, by omega⟩
  have h0n : i₀ < iₙ := by simp only [Fin.lt_def, i₀, iₙ]; omega
  obtain ⟨r, hr⟩ := (isDerivedCenter_iff hn _).mp
    (isDerivedCenter_map φ.symm ((isDerivedCenter_iff hn _).mpr ⟨(1 : S), rfl⟩))
  have hφr : φ (mkLie (strictUnit (Φ := Φ) i₀ iₙ h0n r)) =
      mkLie (strictUnit (Φ := Φ) i₀ iₙ h0n (1 : S)) := by
    rw [hr, LieEquiv.apply_symm_apply]
  have hbrR : ⁅diagUnit (R := R) i₀ (1 : Φ), strictUnit (Φ := Φ) i₀ iₙ h0n r⁆ =
      strictUnit i₀ iₙ h0n r := by
    rw [lie_diagUnit_strictUnit]; simp [h0n.ne]
  have hbrS_q : mkLie ⁅M₀, strictUnit (Φ := Φ) i₀ iₙ h0n (1 : S)⁆ =
      mkLie (strictUnit (Φ := Φ) i₀ iₙ h0n (1 : S)) := by
    have h1 := congrArg (φ ∘ mkLie) hbrR
    dsimp only [Function.comp_apply] at h1
    simp only [i₀, LieHom.map_lie, LieEquiv.map_lie, hM₀, hφr] at h1
    exact h1
  have hbrS : ⁅M₀, strictUnit (Φ := Φ) i₀ iₙ h0n (1 : S)⁆ =
      strictUnit (Φ := Φ) i₀ iₙ h0n (1 : S) :=
    lie_eq_of_mkLie_lie_eq (lie_mem_strictUpperIdeal _ _)
      (strictUnit_mem_strictUpperIdeal _ _ _ _) hbrS_q
  have hent := congrFun (congrFun (congrArg Subtype.val hbrS) i₀) iₙ
  rw [(lie_strictUnit_entry M₀ i₀ iₙ h0n (1 : S)).1, coe_strictUnit, Matrix.single_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h)] at hent
  simp only [Algebra.smul_def, mul_one, ← map_mul, ← map_sub, ← map_one (algebraMap Φ S)] at hent
  exact FaithfulSMul.algebraMap_injective Φ S hent

private lemma lm1_step3 [FaithfulSMul Φ S] (hn : 3 ≤ n)
    (φ : LieQuotient Φ n R ≃ₗ⁅Φ⁆ LieQuotient Φ n S)
    {M₀ : upperTriangularAlg Φ n S}
    (hM₀ : φ (mkLie (diagUnit ⟨0, by omega⟩ 1)) = mkLie M₀)
    {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    (diagScalar M₀ i - diagScalar M₀ j) * (diagScalar M₀ j - diagScalar M₀ k) = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨A, hA⟩ := exists_mkLie (φ.symm (mkLie (strictUnit (Φ := Φ) i j hij (1 : S))))
  obtain ⟨B, hB⟩ := exists_mkLie (φ.symm (mkLie (strictUnit (Φ := Φ) j k hjk (1 : S))))
  have hφA : φ (mkLie A) = mkLie (strictUnit (Φ := Φ) i j hij (1 : S)) := by
    rw [hA, LieEquiv.apply_symm_apply]
  have hφB : φ (mkLie B) = mkLie (strictUnit (Φ := Φ) j k hjk (1 : S)) := by
    rw [hB, LieEquiv.apply_symm_apply]
  have h0R : mkLie ⁅⁅diagUnit (Φ := Φ) (R := R) i₀ (1 : Φ), A⁆,
      ⁅diagUnit (Φ := Φ) (R := R) i₀ (1 : Φ), B⁆⁆ = 0 := by
    rw [ad_diagUnit0_derived_comm hn A B, map_zero]
  have h0S_q : mkLie ⁅⁅M₀, strictUnit (Φ := Φ) i j hij (1 : S)⁆,
      ⁅M₀, strictUnit (Φ := Φ) j k hjk (1 : S)⁆⁆ = 0 := by
    have h1 := congrArg φ h0R
    simp only [i₀, LieHom.map_lie, LieEquiv.map_lie, hM₀, hφA, hφB, map_zero] at h1
    exact h1
  have h0S : ⁅⁅M₀, strictUnit (Φ := Φ) i j hij (1 : S)⁆,
      ⁅M₀, strictUnit (Φ := Φ) j k hjk (1 : S)⁆⁆ = 0 :=
    lie_eq_of_mkLie_lie_eq (lie_mem_strictUpperIdeal _ _) (zero_mem _) (by simpa using h0S_q)
  set c₁ := diagScalar M₀ i - diagScalar M₀ j
  set c₂ := diagScalar M₀ j - diagScalar M₀ k
  set R₁ := ⁅M₀, strictUnit (Φ := Φ) i j hij (1 : S)⁆ - strictUnit i j hij (c₁ • (1 : S))
  set R₂ := ⁅M₀, strictUnit (Φ := Φ) j k hjk (1 : S)⁆ - strictUnit j k hjk (c₂ • (1 : S))
  have hR₁ : R₁ ∈ strictUpperPow Φ n S (j.1 - i.1 + 1) := lie_diag_part_strictUnit M₀ i j hij _
  have hR₂ : R₂ ∈ strictUpperPow Φ n S (k.1 - j.1 + 1) := lie_diag_part_strictUnit M₀ j k hjk _
  have hd₁ : ⁅M₀, strictUnit (Φ := Φ) i j hij (1 : S)⁆ = strictUnit i j hij (c₁ • (1 : S)) + R₁ :=
    (add_sub_cancel _ _).symm
  have hd₂ : ⁅M₀, strictUnit (Φ := Φ) j k hjk (1 : S)⁆ = strictUnit j k hjk (c₂ • (1 : S)) + R₂ :=
    (add_sub_cancel _ _).symm
  rw [hd₁, hd₂, add_lie, lie_add, lie_add] at h0S
  have he1 : strictUnit (Φ := Φ) i j hij (c₁ • (1 : S)) ∈ strictUpperPow Φ n S (j.1 - i.1) :=
    strictUnit_mem_strictUpperPow i j hij (by omega) _
  have he2 : strictUnit (Φ := Φ) j k hjk (c₂ • (1 : S)) ∈ strictUpperPow Φ n S (k.1 - j.1) :=
    strictUnit_mem_strictUpperPow j k hjk (by omega) _
  have hrem1 : ⁅strictUnit (Φ := Φ) i j hij (c₁ • (1 : S)), R₂⁆ ∈
      strictUpperPow Φ n S (k.1 - i.1 + 1) := by
    have hexp : j.1 - i.1 + (k.1 - j.1 + 1) = k.1 - i.1 + 1 := by omega
    have hexp2 : k.1 - j.1 + 1 + (j.1 - i.1) = k.1 - i.1 + 1 := by omega
    exact sub_mem (hexp ▸ mul_mem_strictUpperPow he1 hR₂) (hexp2 ▸ mul_mem_strictUpperPow hR₂ he1)
  have hrem2 : ⁅R₁, strictUnit (Φ := Φ) j k hjk (c₂ • (1 : S))⁆ ∈
      strictUpperPow Φ n S (k.1 - i.1 + 1) := by
    have hexp : j.1 - i.1 + 1 + (k.1 - j.1) = k.1 - i.1 + 1 := by omega
    have hexp2 : k.1 - j.1 + (j.1 - i.1 + 1) = k.1 - i.1 + 1 := by omega
    exact sub_mem (hexp ▸ mul_mem_strictUpperPow hR₁ he2) (hexp2 ▸ mul_mem_strictUpperPow he2 hR₁)
  have hrem3 : ⁅R₁, R₂⁆ ∈ strictUpperPow Φ n S (k.1 - i.1 + 1) := by
    intro p q hpq
    rw [Ring.lie_def, Subalgebra.coe_sub, Matrix.sub_apply,
      mul_mem_strictUpperPow hR₁ hR₂ p q (by omega),
      mul_mem_strictUpperPow hR₂ hR₁ p q (by omega), sub_self]
  have hent := congrFun (congrFun (congrArg Subtype.val h0S) i) k
  simp only [Subalgebra.coe_add, Matrix.add_apply, ZeroMemClass.coe_zero, Matrix.zero_apply,
    hrem1 i k (by omega), hrem2 i k (by omega), hrem3 i k (by omega), add_zero] at hent
  rw [lie_strictUnit_strictUnit] at hent
  have hki : k ≠ i := (hij.trans hjk).ne'
  simp only [↓reduceDIte, hki, sub_zero, coe_strictUnit, Matrix.single_apply, and_self, ↓reduceIte,
    Algebra.smul_def, mul_one, ← map_mul, ← map_zero (algebraMap Φ S)] at hent
  exact FaithfulSMul.algebraMap_injective Φ S hent

private lemma step4_beta_eq [FaithfulSMul Φ S] (hn : 3 ≤ n)
    (φ : LieQuotient Φ n R ≃ₗ⁅Φ⁆ LieQuotient Φ n S)
    {h : Φ} (hh : IsIdempotentElem h) {M₂ N₂ : upperTriangularAlg Φ n S}
    (hM₂ : φ (mkLie (diagUnit ⟨0, by omega⟩ h)) = mkLie M₂)
    (hN₂ : φ (mkLie (diagUnit ⟨1, by omega⟩ h)) = mkLie N₂)
    (hN₂_h : ∀ r : Fin n, h * diagScalar N₂ r = diagScalar N₂ r)
    {i j : Fin n} (hij2 : i.1 + 2 ≤ j.1)
    (hMi : diagScalar M₂ i = h) (hMj : diagScalar M₂ j = 0) :
    diagScalar N₂ i = diagScalar N₂ j := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hij : i < j := Fin.lt_def.mpr (by omega)
  have h01 : i₀ < i₁ := by simp only [Fin.lt_def, i₀, i₁]; omega
  obtain ⟨Y, hY⟩ := exists_mkLie (φ.symm (mkLie (strictUnit (Φ := Φ) i j hij (1 : S))))
  have hφY : φ (mkLie Y) = mkLie (strictUnit (Φ := Φ) i j hij (1 : S)) := by
    rw [hY, LieEquiv.apply_symm_apply]
  have hbrR : ⁅⁅Y, diagUnit (R := R) i₀ h⁆, diagUnit (R := R) i₁ h⁆ =
      strictUnit i₀ i₁ h01 (- h • (Y : Matrix (Fin n) (Fin n) R) i₀ i₁) := by
    ext r s
    simp only [Ring.lie_def, Subalgebra.coe_sub, Matrix.sub_apply, mul_diagUnit_apply,
      diagUnit_mul_apply, coe_strictUnit, Matrix.single_apply]
    by_cases hr0 : r = i₀
    · subst hr0
      by_cases hs1 : s = i₁
      · subst hs1
        have h10 : i₁ ≠ i₀ := h01.ne'
        have h01' : i₀ ≠ i₁ := h01.ne
        simp only [h10, h01', ↓reduceIte, sub_zero, zero_sub, neg_smul, and_self]
        rw [smul_neg, smul_smul, hh.eq]
      · by_cases hs0 : s = i₀ <;>
          simp [hs1, hs0, Ne.symm hs1, h01.ne, h01.ne']
    · have hri0 : i₀ < r := Fin.lt_def.mpr (by
        have : r.1 ≠ 0 := fun h0 ↦ hr0 (Fin.ext h0)
        dsimp [i₀]; omega)
      have hYr0 : (Y : Matrix (Fin n) (Fin n) R) r i₀ = 0 := isUpperTriangular_of_mem Y hri0
      by_cases hs1 : s = i₁
      · subst hs1
        by_cases hr1 : r = i₁
        · subst hr1; simp [h01.ne, h01.ne']
        · simp [h01.ne', hr0, hr1, Ne.symm hr0]
      · by_cases hr1 : r = i₁
        · subst hr1
          by_cases hs0 : s = i₀ <;>
            simp [h01.ne, h01.ne', hs0, hs1, hYr0]
        · simp [hr1, hs1, Ne.symm hr0]
  have h1 : ⁅strictUnit (Φ := Φ) i j hij (1 : S), M₂⁆ =
      strictUnit i j hij (- algebraMap Φ S h) -
        (⁅M₂, strictUnit (Φ := Φ) i j hij (1 : S)⁆ -
          strictUnit i j hij ((diagScalar M₂ i - diagScalar M₂ j) • (1 : S))) := by
    rw [hMi, hMj, sub_zero, Algebra.smul_def, mul_one, ← lie_skew, strictUnit_neg]
    abel
  set R₁ := ⁅M₂, strictUnit (Φ := Φ) i j hij (1 : S)⁆ -
    strictUnit i j hij ((diagScalar M₂ i - diagScalar M₂ j) • (1 : S))
  have hR₁ : R₁ ∈ strictUpperPow Φ n S (j.1 - i.1 + 1) := lie_diag_part_strictUnit M₂ i j hij _
  set cβ := diagScalar N₂ i - diagScalar N₂ j
  set R₂ := ⁅N₂, strictUnit (Φ := Φ) i j hij (- algebraMap Φ S h)⁆ -
    strictUnit i j hij (cβ • (- algebraMap Φ S h))
  have hR₂ : R₂ ∈ strictUpperPow Φ n S (j.1 - i.1 + 1) := lie_diag_part_strictUnit N₂ i j hij _
  have h2 : ⁅⁅strictUnit (Φ := Φ) i j hij (1 : S), M₂⁆, N₂⁆ =
      strictUnit i j hij (cβ • algebraMap Φ S h) - R₂ + ⁅N₂, R₁⁆ := by
    rw [h1, sub_lie]
    have hsk1 : ⁅strictUnit (Φ := Φ) i j hij (- algebraMap Φ S h), N₂⁆ =
        -⁅N₂, strictUnit (Φ := Φ) i j hij (- algebraMap Φ S h)⁆ := (lie_skew _ _).symm
    have hsk2 : ⁅R₁, N₂⁆ = -⁅N₂, R₁⁆ := (lie_skew _ _).symm
    have hd2 : ⁅N₂, strictUnit (Φ := Φ) i j hij (- algebraMap Φ S h)⁆ =
        strictUnit i j hij (cβ • (- algebraMap Φ S h)) + R₂ := (add_sub_cancel _ _).symm
    rw [hsk1, hsk2, hd2, neg_add, smul_neg, strictUnit_neg, neg_neg]
    abel
  have h2_pow2 : ⁅⁅strictUnit (Φ := Φ) i j hij (1 : S), M₂⁆, N₂⁆ ∈ strictUpperPow Φ n S 2 := by
    rw [h2]
    refine add_mem (sub_mem (strictUnit_mem_strictUpperPow i j hij (by omega) _) ?_) ?_
    · intro p q hpq; exact hR₂ p q (by omega)
    · intro p q hpq; exact lie_mem_strictUpperPow_left N₂ hR₁ p q (by omega)
  have hq : φ (mkLie ⁅⁅Y, diagUnit (R := R) i₀ h⁆, diagUnit (R := R) i₁ h⁆) =
      mkLie ⁅⁅strictUnit (Φ := Φ) i j hij (1 : S), M₂⁆, N₂⁆ := by
    rw [LieHom.map_lie, LieHom.map_lie, LieEquiv.map_lie, LieEquiv.map_lie, hφY, hM₂, hN₂,
      ← LieHom.map_lie, ← LieHom.map_lie]
  have hback := isStrictUpperPowElem_map φ.symm (by omega) ⟨_, h2_pow2, rfl⟩
  rw [← hq, LieEquiv.symm_apply_apply] at hback
  rcases hback with ⟨U, hU, hU_eq⟩
  have heqR : ⁅⁅Y, diagUnit (R := R) i₀ h⁆, diagUnit (R := R) i₁ h⁆ = U :=
    lie_eq_of_mkLie_lie_eq (lie_mem_strictUpperIdeal _ _)
      (strictUpperPow_le_strictUpperIdeal (by omega) hU) hU_eq.symm
  have h01_zero : ((⁅⁅Y, diagUnit (R := R) i₀ h⁆, diagUnit (R := R) i₁ h⁆ :
      upperTriangularAlg Φ n R) : Matrix (Fin n) (Fin n) R) i₀ i₁ = 0 := by
    rw [heqR]; exact hU i₀ i₁ (by simp only [i₀, i₁]; omega)
  rw [hbrR, coe_strictUnit, Matrix.single_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h)] at h01_zero
  have hbrR_zero : ⁅⁅Y, diagUnit (R := R) i₀ h⁆, diagUnit (R := R) i₁ h⁆ = 0 := by
    rw [hbrR, h01_zero, strictUnit_zero]
  have hbrS_zero : ⁅⁅strictUnit (Φ := Φ) i j hij (1 : S), M₂⁆, N₂⁆ = 0 :=
    lie_eq_of_mkLie_lie_eq (lie_mem_strictUpperIdeal _ _) (zero_mem _)
      (by rw [← hq, hbrR_zero, map_zero, map_zero, map_zero])
  have hent := congrFun (congrFun (congrArg Subtype.val hbrS_zero) i) j
  rw [h2, Subalgebra.coe_add, Subalgebra.coe_sub, Matrix.add_apply, Matrix.sub_apply,
    coe_strictUnit, Matrix.single_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h),
    hR₂ i j (by omega), lie_mem_strictUpperPow_left N₂ hR₁ i j (by omega),
    sub_zero, add_zero, ZeroMemClass.coe_zero, Matrix.zero_apply,
    Algebra.smul_def, ← map_mul, ← map_zero (algebraMap Φ S)] at hent
  have hmul0 : cβ * h = 0 := FaithfulSMul.algebraMap_injective Φ S hent
  have hdiff : cβ * h = diagScalar N₂ i - diagScalar N₂ j := by
    dsimp [cβ]
    rw [sub_mul, mul_comm (diagScalar N₂ i) h, mul_comm (diagScalar N₂ j) h, hN₂_h i, hN₂_h j]
  exact sub_eq_zero.mp (hdiff.symm.trans hmul0)

private lemma nilpotent_ad_force_zero [FaithfulSMul Φ R] (hn : 3 ≤ n)
    (φ : LieQuotient Φ n R ≃ₗ⁅Φ⁆ LieQuotient Φ n S)
    {h : Φ} (hh : IsIdempotentElem h) {N : upperTriangularAlg Φ n S}
    (hN : φ (mkLie (diagUnit ⟨1, by omega⟩ h)) = mkLie N)
    (hdiag : ∀ r : Fin n, diagScalar N r = diagScalar N ⟨0, by omega⟩) :
    h = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ < i₁ := by simp only [Fin.lt_def, i₀, i₁]; omega
  let N' := N - algebraMap Φ (upperTriangularAlg Φ n S) (diagScalar N i₀)
  have hN'_ideal : N' ∈ strictUpperIdeal Φ n S := by
    intro r
    have h1 : ((N' : upperTriangularAlg Φ n S) : Matrix (Fin n) (Fin n) S) r r =
        (N : Matrix (Fin n) (Fin n) S) r r - algebraMap Φ S (diagScalar N i₀) := by
      simp [N', Algebra.algebraMap_eq_smul_one]
    rw [h1, ← algebraMap_diagScalar N r, hdiag r, sub_self]
  have hmkN' : mkLie N' = φ (mkLie (diagUnit i₁ h)) := by
    rw [(mkLie_eq_iff.mpr ⟨diagScalar N i₀, (sub_sub_cancel N _).symm⟩).symm, hN]
  have had_pow_R : ∀ (m : ℕ) (hm : 1 ≤ m),
      ((LieAlgebra.ad Φ (upperTriangularAlg Φ n R) (diagUnit i₁ h)) ^ m)
        (strictUnit (Φ := Φ) i₀ i₁ h01 (1 : R)) =
      strictUnit i₀ i₁ h01 ((-h) ^ m • (1 : R)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
      · rw [pow_one, LieAlgebra.ad_apply, lie_diagUnit_strictUnit]
        have h10 : i₁ ≠ i₀ := h01.ne'
        simp [h10, neg_smul, strictUnit_neg]
      · rw [pow_succ', mul_apply_eq_comp, ih hmpos, LieAlgebra.ad_apply, lie_diagUnit_strictUnit]
        have h10 : i₁ ≠ i₀ := h01.ne'
        simp only [h10, ↓reduceIte, zero_sub, smul_smul, pow_succ']
        rw [← strictUnit_neg, ← neg_smul]
        congr 2; ring
  have had_comm : ∀ (m : ℕ) (X : upperTriangularAlg Φ n R) (Y : upperTriangularAlg Φ n S),
      φ (mkLie X) = mkLie Y →
      φ (mkLie (((LieAlgebra.ad Φ (upperTriangularAlg Φ n R) (diagUnit i₁ h)) ^ m) X)) =
        mkLie (((LieAlgebra.ad Φ (upperTriangularAlg Φ n S) N') ^ m) Y) := by
    intro m
    induction m with
    | zero => intro X Y hXY; simpa using hXY
    | succ m ih =>
      intro X Y hXY
      rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply,
        pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply,
        LieHom.map_lie, LieHom.map_lie, LieEquiv.map_lie, ← hmkN', ih X Y hXY]
  obtain ⟨Y₀, hY₀⟩ := exists_mkLie (φ (mkLie (strictUnit (Φ := Φ) i₀ i₁ h01 (1 : R))))
  have hqn := had_comm n (strictUnit (Φ := Φ) i₀ i₁ h01 (1 : R)) Y₀ hY₀.symm
  rw [had_pow_R n (by omega), ad_pow_eq_zero_of_mem_strictUpperIdeal hN'_ideal Y₀, map_zero] at hqn
  have hqR : mkLie (strictUnit (Φ := Φ) i₀ i₁ h01 ((-h) ^ n • (1 : R))) = 0 :=
    φ.injective (hqn.trans (map_zero φ).symm)
  have hzeroR : strictUnit (Φ := Φ) i₀ i₁ h01 ((-h) ^ n • (1 : R)) = 0 :=
    (mkLie_eq_zero_iff_eq_zero_of_mem_strictUpper (strictUnit_mem_strictUpperIdeal _ _ _ _)).mp hqR
  have hent := congrFun (congrFun (congrArg Subtype.val hzeroR) i₀) i₁
  rw [coe_strictUnit, Matrix.single_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h),
    ZeroMemClass.coe_zero, Matrix.zero_apply, Algebra.smul_def, mul_one,
    ← map_zero (algebraMap Φ R)] at hent
  have hpow0 : (-h) ^ n = 0 := FaithfulSMul.algebraMap_injective Φ R hent
  have hmul : ∀ m : ℕ, 1 ≤ m → (-h) ^ m = (-1 : Φ) ^ m * h := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
      · simp
      · calc
          (-h) ^ (m + 1) = (-h) * (-h) ^ m := pow_succ' _ _
          _ = (-h) * ((-1 : Φ) ^ m * h) := by rw [ih hmpos]
          _ = (-1 : Φ) ^ m * (-1 : Φ) * (h * h) := by ring
          _ = (-1 : Φ) ^ (m + 1) * h := by rw [hh.eq, pow_succ']; ring
  have hsign : (-1 : Φ) ^ n * h = 0 := (hmul n (by omega)).symm.trans hpow0
  calc
    h = (-1 : Φ) ^ n * ((-1 : Φ) ^ n * h) := by rw [← mul_assoc, ← mul_pow]; ring
    _ = 0 := by rw [hsign, mul_zero]

private lemma lm1_step4 [FaithfulSMul Φ R] [FaithfulSMul Φ S] (hn : 3 ≤ n)
    (φ : LieQuotient Φ n R ≃ₗ⁅Φ⁆ LieQuotient Φ n S)
    {M₀ : upperTriangularAlg Φ n S}
    (hM₀ : φ (mkLie (diagUnit ⟨0, by omega⟩ 1)) = mkLie M₀)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (heq : ∀ i : Fin n, i.1 < k → diagScalar M₀ i = diagScalar M₀ ⟨0, by omega⟩)
    (hne : diagScalar M₀ ⟨k, hkn⟩ ≠ diagScalar M₀ ⟨0, by omega⟩) :
    k = 1 ∨ k = n - 1 := by
  by_contra hnot
  push Not at hnot
  have hk2 : 2 ≤ k := by omega
  have hkn2 : k ≤ n - 2 := by omega
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let ik : Fin n := ⟨k, hkn⟩
  let ik1 : Fin n := ⟨k + 1, by omega⟩
  let h : Φ := diagScalar M₀ i₀ - diagScalar M₀ ik
  have hh : IsIdempotentElem h :=
    lm1_step1 hn φ hM₀ (by simp only [Fin.lt_def, i₀, ik]; omega)
  have hh_ne : h ≠ 0 := sub_ne_zero.mpr hne.symm
  let M₁ := M₀ - algebraMap Φ (upperTriangularAlg Φ n S) (diagScalar M₀ ik)
  have hmkM₁ : mkLie M₁ = φ (mkLie (diagUnit i₀ 1)) := by
    rw [(mkLie_eq_iff.mpr ⟨diagScalar M₀ ik, (sub_sub_cancel M₀ _).symm⟩).symm, hM₀]
  let M₂ := h • M₁
  have hmkM₂ : φ (mkLie (diagUnit i₀ h)) = mkLie M₂ := by
    have h1 : diagUnit (R := R) i₀ h = h • diagUnit i₀ 1 := by simp
    rw [h1, map_smul, map_smul, ← hmkM₁, map_smul]
  have hM₂_lt : ∀ i : Fin n, i.1 < k → diagScalar M₂ i = h := by
    intro i hi
    simp only [M₂, M₁, diagScalar_smul, diagScalar_sub, diagScalar_algebraMap, heq i hi]
    exact hh.eq
  have hM₂_ge : ∀ j : Fin n, k ≤ j.1 → diagScalar M₂ j = 0 := by
    intro j hj
    simp only [M₂, M₁, diagScalar_smul, diagScalar_sub, diagScalar_algebraMap]
    rcases eq_or_lt_of_le hj with hjk_eq | hkj
    · have : j = ik := Fin.ext hjk_eq.symm
      subst this; simp
    · have h0k : i₀ < ik := by simp only [Fin.lt_def, i₀, ik]; omega
      have hkj' : ik < j := by dsimp [ik]; exact Fin.lt_def.mpr hkj
      have h3 := lm1_step3 hn φ hM₀ h0k hkj'
      calc
        h * (diagScalar M₀ j - diagScalar M₀ ik) =
            -((diagScalar M₀ i₀ - diagScalar M₀ ik) * (diagScalar M₀ ik - diagScalar M₀ j)) := by
          dsimp [h]; ring
        _ = 0 := by rw [h3, neg_zero]
  obtain ⟨N₀, hN₀⟩ := exists_mkLie (φ (mkLie (diagUnit i₁ 1)))
  let N₂ := h • N₀
  have hmkN₂ : φ (mkLie (diagUnit i₁ h)) = mkLie N₂ := by
    have h1 : diagUnit (R := R) i₁ h = h • diagUnit i₁ 1 := by simp
    rw [h1, map_smul, map_smul, ← hN₀, map_smul]
  have hN₂_h : ∀ r : Fin n, h * diagScalar N₂ r = diagScalar N₂ r := by
    intro r; simp only [N₂, diagScalar_smul, ← mul_assoc, hh.eq]
  have hβ_ge : ∀ j : Fin n, k ≤ j.1 → diagScalar N₂ i₀ = diagScalar N₂ j := by
    intro j hj
    exact step4_beta_eq hn φ hh hmkM₂ hmkN₂ hN₂_h (by dsimp [i₀]; omega)
      (hM₂_lt i₀ (by dsimp [i₀]; omega)) (hM₂_ge j hj)
  have hβ_lt : ∀ i : Fin n, i.1 < k → diagScalar N₂ i = diagScalar N₂ i₀ := by
    intro i hi
    rcases eq_or_lt_of_le (Nat.zero_le i.1) with hi0 | hipos
    · have : i = i₀ := Fin.ext hi0.symm
      subst this; rfl
    · exact (step4_beta_eq hn φ hh hmkM₂ hmkN₂ hN₂_h (i := i) (j := ik1)
        (by dsimp [ik1]; omega) (hM₂_lt i hi) (hM₂_ge ik1 (by dsimp [ik1]; omega))).trans
        (hβ_ge ik1 (by dsimp [ik1]; omega)).symm
  have hβ_all : ∀ r : Fin n, diagScalar N₂ r = diagScalar N₂ i₀ := fun r ↦
    if hrk : r.1 < k then hβ_lt r hrk else (hβ_ge r (not_lt.mp hrk)).symm
  exact hh_ne (nilpotent_ad_force_zero hn φ hh hmkN₂ hβ_all)

private lemma lm1_step5 [FaithfulSMul Φ R] [FaithfulSMul Φ S] (hn : 3 ≤ n)
    (φ : LieQuotient Φ n R ≃ₗ⁅Φ⁆ LieQuotient Φ n S)
    {M₀ : upperTriangularAlg Φ n S}
    (hM₀ : φ (mkLie (diagUnit ⟨0, by omega⟩ 1)) = mkLie M₀)
    {q : ℕ} (hq1 : 1 ≤ q) (hqn : q < n)
    (heq : ∀ j : Fin n, j.1 < q → diagScalar M₀ j.rev = diagScalar M₀ ⟨n - 1, by omega⟩)
    (hne : diagScalar M₀ (⟨q, hqn⟩ : Fin n).rev ≠ diagScalar M₀ ⟨n - 1, by omega⟩) :
    q = 1 ∨ q = n - 1 := by
  let π : LieQuotient Φ n R ≃ₗ⁅Φ⁆ LieQuotient Φ n Sᵐᵒᵖ := φ.trans antiTransposeLieEquiv
  let M₀' : upperTriangularAlg Φ n Sᵐᵒᵖ := -MulOpposite.unop (antiTranspose Φ n S M₀)
  have hM₀' : π (mkLie (diagUnit ⟨0, by omega⟩ 1)) = mkLie M₀' := by
    simp only [π, LieEquiv.trans_apply, hM₀, antiTransposeLieEquiv_mkLie, M₀']
  have hdiag' : ∀ j : Fin n, diagScalar M₀' j = -diagScalar M₀ j.rev := by
    intro j
    rw [diagScalar_eq_iff]
    simp only [M₀', Subalgebra.coe_neg, Matrix.neg_apply, antiTranspose_apply,
      ← algebraMap_diagScalar M₀ j.rev, map_neg, MulOpposite.algebraMap_apply]
  have hrev0 : (⟨0, by omega⟩ : Fin n).rev = ⟨n - 1, by omega⟩ := by ext; simp [Fin.val_rev]
  refine lm1_step4 hn π hM₀' hq1 hqn ?_ ?_
  · intro j hj; rw [hdiag' j, hdiag' ⟨0, by omega⟩, hrev0, heq j hj]
  · rw [hdiag' ⟨q, hqn⟩, hdiag' ⟨0, by omega⟩, hrev0]
    exact fun h ↦ hne (neg_inj.mp h)

/-- Lemma 1: For $n \ge 3$ and a $\Phi$-Lie algebra isomorphism
$\varphi : T(R)^{(-)} / (\Phi \cdot I_R) \simeqₗ[\Phi] T(S)^{(-)} / (\Phi \cdot I_S)$, there
exists an idempotent $h \in \Phi$ such that $\varphi(e_{11}(1_R) + \Phi \cdot I_R)$ has a
representative $M \in T(S)$ with diagonal $\mathrm{diag}(h, 0, \dots, 0, h - 1)$. -/
theorem lemma1_idempotent_diag [FaithfulSMul Φ R] [FaithfulSMul Φ S] (hn : 3 ≤ n)
    (φ : LieQuotient Φ n R ≃ₗ⁅Φ⁆ LieQuotient Φ n S) :
    ∃ (h : Φ) (_ : IsIdempotentElem h) (M : upperTriangularAlg Φ n S),
      φ (mkLie (diagUnit ⟨0, by omega⟩ 1)) = mkLie M ∧
      diagScalar M ⟨0, by omega⟩ = h ∧
      (∀ i : Fin n, 0 < i.1 → i.1 < n - 1 → diagScalar M i = 0) ∧
      diagScalar M ⟨n - 1, by omega⟩ = h - 1 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let iₙ₂ : Fin n := ⟨n - 2, by omega⟩
  let iₙ : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨M₀, hM₀_symm⟩ := exists_mkLie (φ (mkLie (diagUnit i₀ 1)))
  have hM₀ : φ (mkLie (diagUnit i₀ 1)) = mkLie M₀ := hM₀_symm.symm
  by_cases hk_all : ∀ i : Fin n, i.1 < n - 1 → diagScalar M₀ i = diagScalar M₀ i₀
  · refine ⟨0, IsIdempotentElem.zero,
      M₀ - algebraMap Φ (upperTriangularAlg Φ n S) (diagScalar M₀ i₀), ?_, ?_, ?_, ?_⟩
    · rw [hM₀, mkLie_eq_iff.mpr ⟨diagScalar M₀ i₀, (sub_sub_cancel M₀ _).symm⟩]
    · simp [i₀]
    · intro i _ hi; simp [hk_all i hi]
    · simp only [diagScalar_sub, diagScalar_algebraMap, zero_sub]
      rw [← lm1_step2 hn φ hM₀]; dsimp [i₀, iₙ]; ring
  · push Not at hk_all
    by_cases hq_all : ∀ i : Fin n, 0 < i.1 → diagScalar M₀ i = diagScalar M₀ iₙ
    · refine ⟨1, IsIdempotentElem.one,
        M₀ - algebraMap Φ (upperTriangularAlg Φ n S) (diagScalar M₀ iₙ), ?_, ?_, ?_, ?_⟩
      · rw [hM₀, mkLie_eq_iff.mpr ⟨diagScalar M₀ iₙ, (sub_sub_cancel M₀ _).symm⟩]
      · simp only [diagScalar_sub, diagScalar_algebraMap]; exact lm1_step2 hn φ hM₀
      · intro i hi0 _; simp [hq_all i hi0]
      · simp [iₙ]
    · push Not at hq_all
      have hk1 : diagScalar M₀ i₁ ≠ diagScalar M₀ i₀ := by
        intro h10
        let P : ℕ → Prop := fun k ↦ ∃ hkn : k < n, diagScalar M₀ ⟨k, hkn⟩ ≠ diagScalar M₀ i₀
        have hPex : ∃ k, P k := by
          rcases hk_all with ⟨i, _, hi_ne⟩; exact ⟨i.1, i.2, by simpa using hi_ne⟩
        classical
        let k := Nat.find hPex
        obtain ⟨hkn, hkne⟩ := Nat.find_spec hPex
        have hmin : ∀ m < k, ¬ P m := fun m hm ↦ Nat.find_min hPex hm
        have hk2 : 2 ≤ k := by
          by_contra hlt2
          rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hlt2) with hk0 | hk1_eq
          · have : (⟨k, hkn⟩ : Fin n) = i₀ := Fin.ext (by dsimp [i₀]; omega)
            exact hkne (congrArg _ this)
          · have : (⟨k, hkn⟩ : Fin n) = i₁ := Fin.ext (by dsimp [i₁]; omega)
            exact hkne ((congrArg _ this).trans h10)
        have heq_lt : ∀ i : Fin n, i.1 < k → diagScalar M₀ i = diagScalar M₀ i₀ := by
          intro i hi; by_contra hine; exact hmin i.1 hi ⟨i.2, by simpa using hine⟩
        rcases lm1_step4 hn φ hM₀ (by omega) hkn heq_lt hkne with h_eq1 | h_eqn
        · omega
        · have hkn1 : k = n - 1 := h_eqn
          rcases hk_all with ⟨i, hi_lt, hi_ne⟩; exact hi_ne (heq_lt i (hkn1 ▸ hi_lt))
      have hq1 : diagScalar M₀ iₙ₂ ≠ diagScalar M₀ iₙ := by
        intro hn2
        let P : ℕ → Prop := fun q ↦
          ∃ hqn : q < n, diagScalar M₀ (⟨q, hqn⟩ : Fin n).rev ≠ diagScalar M₀ iₙ
        have hPex : ∃ q, P q := by
          rcases hq_all with ⟨i, _, hine⟩
          refine ⟨i.rev.1, i.rev.2, ?_⟩
          have hrev : (⟨i.rev.1, i.rev.2⟩ : Fin n).rev = i := Fin.rev_rev i
          rwa [hrev]
        classical
        let q := Nat.find hPex
        obtain ⟨hqn, hqne⟩ := Nat.find_spec hPex
        have hmin : ∀ m < q, ¬ P m := fun m hm ↦ Nat.find_min hPex hm
        have hq2 : 2 ≤ q := by
          by_contra hlt2
          rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hlt2) with hq0 | hq1_eq
          · have : (⟨q, hqn⟩ : Fin n).rev = iₙ := by ext; simp [Fin.val_rev, iₙ]; omega
            exact hqne (congrArg _ this)
          · have : (⟨q, hqn⟩ : Fin n).rev = iₙ₂ := by ext; simp [Fin.val_rev, iₙ₂]; omega
            exact hqne ((congrArg _ this).trans hn2)
        have heq_lt : ∀ j : Fin n, j.1 < q → diagScalar M₀ j.rev = diagScalar M₀ iₙ := by
          intro j hj; by_contra hjne; exact hmin j.1 hj ⟨j.2, by simpa using hjne⟩
        rcases lm1_step5 hn φ hM₀ (by omega) hqn heq_lt hqne with h_eq1 | h_eqn
        · omega
        · have hqn1 : q = n - 1 := h_eqn
          rcases hq_all with ⟨i, hi0, hine⟩
          have hrev_lt : i.rev.1 < n - 1 := by simp [Fin.val_rev]; omega
          have hrev_eq : i.rev.rev = i := Fin.rev_rev i
          exact hine (hrev_eq ▸ heq_lt i.rev (hqn1 ▸ hrev_lt))
      let M := M₀ - algebraMap Φ (upperTriangularAlg Φ n S) (diagScalar M₀ i₁)
      have hmkM : φ (mkLie (diagUnit i₀ 1)) = mkLie M := by
        rw [hM₀, mkLie_eq_iff.mpr ⟨diagScalar M₀ i₁, (sub_sub_cancel M₀ _).symm⟩]
      let h : Φ := diagScalar M₀ i₀ - diagScalar M₀ i₁
      have hh : IsIdempotentElem h :=
        lm1_step1 hn φ hM₀ (by simp only [Fin.lt_def, i₀, i₁]; omega)
      have hMi₀ : diagScalar M i₀ = h := by simp [M, h]
      have hMi₁ : diagScalar M i₁ = 0 := by simp [M]
      have hMiₙ : diagScalar M iₙ = h - 1 := by
        simp only [M, diagScalar_sub, diagScalar_algebraMap]
        rw [← lm1_step2 hn φ hM₀]; dsimp [h, i₀, iₙ]; ring
      have hhM_ge : ∀ j : Fin n, 2 ≤ j.1 → h * diagScalar M j = 0 := by
        intro j hj
        have h01 : i₀ < i₁ := by simp only [Fin.lt_def, i₀, i₁]; omega
        have h1j : i₁ < j := by simp only [Fin.lt_def, i₁]; omega
        have h3 := lm1_step3 hn φ hM₀ h01 h1j
        calc
          h * diagScalar M j =
              -((diagScalar M₀ i₀ - diagScalar M₀ i₁) * (diagScalar M₀ i₁ - diagScalar M₀ j)) := by
            simp only [M, diagScalar_sub, diagScalar_algebraMap, h]; ring
          _ = 0 := by rw [h3, neg_zero]
      let z : Φ := diagScalar M₀ iₙ₂ - diagScalar M₀ iₙ
      have hz : IsIdempotentElem z :=
        lm1_step1 hn φ hM₀ (by simp only [Fin.lt_def, iₙ₂, iₙ]; omega)
      have hz_eq : z = diagScalar M iₙ₂ - diagScalar M iₙ := by simp [M, z]
      have hhz : h * z = 0 := by
        rw [hz_eq, mul_sub]
        have h1 : h * diagScalar M iₙ₂ = 0 := by
          rcases eq_or_lt_of_le hn with rfl | hn4
          · have : iₙ₂ = i₁ := Fin.ext (by simp [iₙ₂, i₁])
            rw [this, hMi₁, mul_zero]
          · exact hhM_ge iₙ₂ (by dsimp [iₙ₂]; omega)
        have h2 : h * diagScalar M iₙ = 0 := by rw [hMiₙ, mul_sub, mul_one, hh.eq, sub_self]
        rw [h1, h2, sub_self]
      let w : Φ := (1 - h) - z
      have hw : IsIdempotentElem w := by
        dsimp [IsIdempotentElem, w]
        calc
          ((1 - h) - z) * ((1 - h) - z)
              = (1 - h) * (1 - h) - 2 * (z - h * z) + z * z := by ring
          _ = (1 - h) - z := by rw [hh.one_sub.eq, hhz, hz.eq]; ring
      have hwh : w * h = 0 := by
        dsimp [w]; calc ((1 - h) - z) * h = (h - h * h) - h * z := by ring
          _ = 0 := by rw [hh.eq, hhz]; ring
      have hwz : w * z = 0 := by
        dsimp [w]; calc ((1 - h) - z) * z = (z - h * z) - z * z := by ring
          _ = 0 := by rw [hhz, hz.eq]; ring
      have hw0 : w = 0 := by
        rcases eq_or_lt_of_le hn with rfl | hn4
        · have hi1n2 : iₙ₂ = i₁ := Fin.ext (by simp [iₙ₂, i₁])
          have hz1h : z = 1 - h := by rw [hz_eq, hi1n2, hMi₁, hMiₙ]; ring
          dsimp [w]; rw [hz1h, sub_self]
        · let M_w' := w • M + algebraMap Φ (upperTriangularAlg Φ n S) w
          have hmkMw' : φ (mkLie (diagUnit i₀ w)) = mkLie M_w' := by
            have h1 : diagUnit (R := R) i₀ w = w • diagUnit i₀ 1 := by simp
            rw [h1, map_smul, map_smul, hmkM, ← map_smul,
              mkLie_eq_iff.mpr ⟨w, (add_sub_cancel_left (w • M) _).symm⟩]
          have hMw'_i₀ : diagScalar M_w' i₀ = w := by simp [M_w', hMi₀, hwh]
          have hMw'_i₁ : diagScalar M_w' i₁ = w := by simp [M_w', hMi₁]
          have hMw'_iₙ₂ : diagScalar M_w' iₙ₂ = 0 := by
            have hdn2 : diagScalar M iₙ₂ = z + (h - 1) := by rw [← hMiₙ, hz_eq]; ring
            simp only [M_w', diagScalar_add, diagScalar_smul, diagScalar_algebraMap, hdn2]
            calc w * (z + (h - 1)) + w = w * z + w * h := by ring
              _ = 0 := by rw [hwz, hwh, add_zero]
          have hMw'_iₙ : diagScalar M_w' iₙ = 0 := by
            simp only [M_w', diagScalar_add, diagScalar_smul, diagScalar_algebraMap, hMiₙ]
            calc w * (h - 1) + w = w * h := by ring
              _ = 0 := hwh
          obtain ⟨N₀, hN₀⟩ := exists_mkLie (φ (mkLie (diagUnit i₁ 1)))
          let N_w := w • N₀
          have hmkNw : φ (mkLie (diagUnit i₁ w)) = mkLie N_w := by
            have h1 : diagUnit (R := R) i₁ w = w • diagUnit i₁ 1 := by simp
            rw [h1, map_smul, map_smul, ← hN₀, map_smul]
          have hNw_w : ∀ r : Fin n, w * diagScalar N_w r = diagScalar N_w r := by
            intro r; simp only [N_w, diagScalar_smul, ← mul_assoc, hw.eq]
          have hproj_beta : ∀ {p : Φ}, IsIdempotentElem p → p * w = p →
              ∀ {a b : Fin n}, a.1 + 2 ≤ b.1 →
              p * diagScalar M_w' a = p → p * diagScalar M_w' b = 0 →
              p * diagScalar N_w a = p * diagScalar N_w b := by
            intro p hp hpw a b hab2 hpa hpb
            have h1 : φ (mkLie (diagUnit i₀ p)) = mkLie (p • M_w') := by
              have h0 : diagUnit (R := R) i₀ p = p • diagUnit i₀ w := by rw [smul_diagUnit, hpw]
              rw [h0, map_smul, map_smul, hmkMw', map_smul]
            have h2 : φ (mkLie (diagUnit i₁ p)) = mkLie (p • N_w) := by
              have h0 : diagUnit (R := R) i₁ p = p • diagUnit i₁ w := by rw [smul_diagUnit, hpw]
              rw [h0, map_smul, map_smul, hmkNw, ← map_smul]
            have h3 : ∀ r : Fin n, p * diagScalar (p • N_w) r = diagScalar (p • N_w) r := by
              intro r; simp only [diagScalar_smul, ← mul_assoc, hp.eq]
            have res := step4_beta_eq hn φ hp h1 h2 h3 hab2
              (by simp [diagScalar_smul, hpa]) (by simp [diagScalar_smul, hpb])
            simpa [diagScalar_smul] using res
          have hβ_iₙ : diagScalar N_w i₀ = diagScalar N_w iₙ :=
            step4_beta_eq hn φ hw hmkMw' hmkNw hNw_w (by dsimp [i₀, iₙ]; omega) hMw'_i₀ hMw'_iₙ
          have hβ_i₁ : diagScalar N_w i₁ = diagScalar N_w i₀ :=
            (step4_beta_eq hn φ hw hmkMw' hmkNw hNw_w (by dsimp [i₁, iₙ]; omega)
              hMw'_i₁ hMw'_iₙ).trans hβ_iₙ.symm
          have hβ_iₙ₂ : diagScalar N_w iₙ₂ = diagScalar N_w i₀ :=
            (step4_beta_eq hn φ hw hmkMw' hmkNw hNw_w (by dsimp [i₀, iₙ₂]; omega)
              hMw'_i₀ hMw'_iₙ₂).symm
          have hβ_all : ∀ j : Fin n, diagScalar N_w j = diagScalar N_w i₀ := by
            intro j
            by_cases hj0 : j.1 = 0
            · have : j = i₀ := Fin.ext hj0; rw [this]
            · by_cases hj1 : j.1 = 1
              · have : j = i₁ := Fin.ext hj1; rw [this, hβ_i₁]
              · by_cases hjn2 : j.1 = n - 2
                · have : j = iₙ₂ := Fin.ext hjn2; rw [this, hβ_iₙ₂]
                · by_cases hjn1 : j.1 = n - 1
                  · have : j = iₙ := Fin.ext hjn1; rw [this, ← hβ_iₙ]
                  · have h1j : i₁ < j := by simp only [Fin.lt_def, i₁]; omega
                    have hid_j : IsIdempotentElem (diagScalar M₀ i₁ - diagScalar M₀ j) :=
                      lm1_step1 hn φ hM₀ h1j
                    let u : Φ := w * (diagScalar M₀ i₁ - diagScalar M₀ j)
                    have huw : u * w = u := by
                      calc
                        u * w = (w * w) * (diagScalar M₀ i₁ - diagScalar M₀ j) := by
                          dsimp [u]; ring
                        _ = u := by rw [hw.eq]
                    have hu_idem : IsIdempotentElem u := by
                      dsimp [IsIdempotentElem]
                      calc
                        u * u = (w * w) * ((diagScalar M₀ i₁ - diagScalar M₀ j) *
                            (diagScalar M₀ i₁ - diagScalar M₀ j)) := by
                          dsimp [u]; ring
                        _ = u := by rw [hw.eq, hid_j.eq]
                    let v : Φ := w - u
                    have hvw : v * w = v := by dsimp [v]; rw [sub_mul, hw.eq, huw]
                    have hv_idem : IsIdempotentElem v := by
                      dsimp [IsIdempotentElem, v]
                      calc _ = w * w - 2 * (u * w) + u * u := by ring
                        _ = w - u := by rw [hw.eq, huw, hu_idem.eq]; ring
                    have hβ_u : u * diagScalar N_w i₀ = u * diagScalar N_w j := by
                      refine hproj_beta hu_idem huw (by dsimp [i₀]; omega) ?_ ?_
                      · rw [hMw'_i₀, huw]
                      · simp only [M_w', diagScalar_add, diagScalar_smul, diagScalar_algebraMap,
                          M, diagScalar_sub, u]
                        calc _ = (w * w) * (-((diagScalar M₀ i₁ - diagScalar M₀ j) *
                              (diagScalar M₀ i₁ - diagScalar M₀ j)) +
                              (diagScalar M₀ i₁ - diagScalar M₀ j)) := by ring
                          _ = 0 := by rw [hw.eq, hid_j.eq]; ring
                    have hβ_v : v * diagScalar N_w j = v * diagScalar N_w iₙ := by
                      refine hproj_beta hv_idem hvw (by dsimp [iₙ]; omega) ?_ ?_
                      · simp only [M_w', diagScalar_add, diagScalar_smul, diagScalar_algebraMap,
                          M, diagScalar_sub, v, u]
                        calc _ = (w * w) * (1 - 2 * (diagScalar M₀ i₁ - diagScalar M₀ j) +
                              (diagScalar M₀ i₁ - diagScalar M₀ j) *
                              (diagScalar M₀ i₁ - diagScalar M₀ j)) := by ring
                          _ = v := by rw [hw.eq, hid_j.eq]; dsimp [v, u]; ring
                      · rw [hMw'_iₙ, mul_zero]
                    have hsum_eq : w * diagScalar N_w j = w * diagScalar N_w i₀ := by
                      calc
                        w * diagScalar N_w j = u * diagScalar N_w j + v * diagScalar N_w j := by
                          dsimp [v]; ring
                        _ = u * diagScalar N_w i₀ + v * diagScalar N_w i₀ := by
                          rw [hβ_u, hβ_v, ← hβ_iₙ]
                        _ = w * diagScalar N_w i₀ := by dsimp [v]; ring
                    rwa [hNw_w j, hNw_w i₀] at hsum_eq
          exact nilpotent_ad_force_zero hn φ hw hmkNw hβ_all
      have hz_eq_1h : z = 1 - h := by
        have h1 : (1 - h) - z = 0 := hw0
        calc z = (1 - h) - ((1 - h) - z) := by ring
          _ = 1 - h := by rw [h1, sub_zero]
      have hMiₙ₂ : diagScalar M iₙ₂ = 0 := by
        have h1 : diagScalar M iₙ₂ - diagScalar M iₙ = 1 - h := hz_eq.symm.trans hz_eq_1h
        rw [hMiₙ] at h1
        calc diagScalar M iₙ₂ = (diagScalar M iₙ₂ - (h - 1)) + (h - 1) := by ring
          _ = 0 := by rw [h1]; ring
      refine ⟨h, hh, M, hmkM, hMi₀, ?_, hMiₙ⟩
      intro j hj0 hjn
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj0) with hj1 | hj2
      · have : j = i₁ := Fin.ext hj1.symm; rw [this, hMi₁]
      · rcases eq_or_lt_of_le (Nat.le_pred_of_lt hjn) with hjn2 | hjn3
        · have : j = iₙ₂ := Fin.ext hjn2; rw [this, hMiₙ₂]
        · have h1j : i₁ < j := by simp only [Fin.lt_def, i₁]; omega
          have hjn2' : j < iₙ₂ := by dsimp [iₙ₂]; exact Fin.lt_def.mpr hjn3
          have h3 := lm1_step3 hn φ hM₀ h1j hjn2'
          have hid_j : IsIdempotentElem (diagScalar M₀ i₁ - diagScalar M₀ j) :=
            lm1_step1 hn φ hM₀ h1j
          have hn2_eq : diagScalar M₀ iₙ₂ = diagScalar M₀ i₁ := by
            have hsub : diagScalar M₀ iₙ₂ - diagScalar M₀ i₁ = 0 := by simpa [M] using hMiₙ₂
            calc diagScalar M₀ iₙ₂ = (diagScalar M₀ iₙ₂ - diagScalar M₀ i₁) + diagScalar M₀ i₁ := by
                  ring
              _ = diagScalar M₀ i₁ := by rw [hsub, zero_add]
          have hdiff_n2 : diagScalar M₀ j - diagScalar M₀ iₙ₂ =
              -(diagScalar M₀ i₁ - diagScalar M₀ j) := by rw [hn2_eq]; ring
          rw [hdiff_n2, mul_neg, neg_eq_zero, hid_j.eq] at h3
          calc diagScalar M j = -(diagScalar M₀ i₁ - diagScalar M₀ j) := by simp [M]
            _ = 0 := by rw [h3, neg_zero]

end Lemma1

end Papers.arxiv_2607_06418
