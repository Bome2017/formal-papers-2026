module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ermes Franch, Chunlei Li, Angelica Piccirillo,
"Decoding Desarguesian spread codes beyond half minimum distance",
arXiv:2607.16890 (v1), https://arxiv.org/abs/2607.16890v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2607_16890/README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Papers.arxiv_2607_16890.SubspaceExpansion
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Counting Linearly Independent Tuples and Grassmannian Fiber Pushforward

Formalizes cardinality formulas for $F$-linearly independent tuples and the uniform Grassmannian
fiber pushforward used in the probabilistic subspace-expansion bounds of Ermes Franch, Chunlei
Li, and Angelica Piccirillo, *"Decoding Desarguesian spread codes beyond half minimum distance"*
(`arXiv:2607.16890v1`).

## Main declarations

* `natCard_space_eq_pow`, `natCard_submodule_eq_pow`, `natCard_notMem_submodule`:
  cardinalities of finite-dimensional vector spaces, subspaces, and subspace complements.
* `linearIndependent_snoc_iff`, `linearIndependentSuccEquiv`,
  `natCard_linearIndependent`, `natCard_linearIndependent_pos`,
  `natCard_linearIndependent_and_span_eq`, `natCard_basis_fin`:
  inductive decomposition and exact counts of linearly independent tuples and ordered bases.
* `natCard_linearIndependent_and_pred_eq`, `natCard_linearIndependent_div_eq_finrank_div_qBinom`:
  uniform Grassmannian fiber pushforward equating tuple and subspace probabilities.

## Source correspondence

* Background counting lemmas supporting Proposition 1 and Proposition 3 in `Decoding.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_16890

open SubspaceCode

/-! ### Counting linearly independent tuples and Grassmannian fiber equivalence -/

section LinearIndependentCount

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Cardinality of a finite-dimensional vector space $V$ over a field $F$ equals
$|F|^{\dim_F V}$. -/
lemma natCard_space_eq_pow [FiniteDimensional F V] :
    Nat.card V = Nat.card F ^ Module.finrank F V := by
  rw [Nat.card_congr (Module.finBasis F V).equivFun.toEquiv, Nat.card_fun, Nat.card_fin]

/-- Cardinality of a subspace $W \le V$ over a field $F$ equals $|F|^{\dim_F W}$. -/
lemma natCard_submodule_eq_pow [FiniteDimensional F V] (W : Submodule F V) :
    Nat.card W = Nat.card F ^ Module.finrank F W :=
  natCard_space_eq_pow (F := F) (V := W)

/-- Cardinality of the complement $V \setminus W$ of a subspace $W \le V$ equals
$|F|^{\dim_F V} - |F|^{\dim_F W}$. -/
lemma natCard_notMem_submodule [Finite F] [FiniteDimensional F V] (W : Submodule F V) :
    Nat.card {x : V // x ∉ W} =
      Nat.card F ^ Module.finrank F V - Nat.card F ^ Module.finrank F W := by
  classical
  have : Finite V := Module.finite_of_finite F
  have hsum : Nat.card W + Nat.card {x : V // x ∉ W} = Nat.card V := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (· ∈ W))
  rw [natCard_submodule_eq_pow (F := F) (V := V) W, natCard_space_eq_pow (F := F) (V := V)] at hsum
  omega

/-- Appending $x \in V$ to an $F$-linearly independent tuple $a : \mathrm{Fin}\,\alpha \to V$
preserves $F$-linear independence if and only if $x \notin \mathrm{span}_F(\mathrm{range}\,a)$. -/
theorem linearIndependent_snoc_iff {α : ℕ} {a : Fin α → V} (ha : LinearIndependent F a) (x : V) :
    LinearIndependent F (Fin.snoc a x) ↔ x ∉ Submodule.span F (Set.range a) := by
  constructor
  · intro hsnoc hx
    have hnot := hsnoc.notMem_span_image (s := ({Fin.last α}ᶜ : Set (Fin (α + 1))))
      (x := Fin.last α) (by simp)
    rw [Fin.snoc_last] at hnot
    apply hnot
    refine Submodule.span_mono ?_ hx
    rintro _ ⟨j, rfl⟩
    exact ⟨j.castSucc, Fin.castSucc_ne_last j, by simp⟩
  · intro hx
    rw [linearIndependent_iff']
    intro s c hc
    have hlast : ∀ hmem : Fin.last α ∈ s, c (Fin.last α) = 0 := by
      intro hmem
      by_contra hne
      have hsplit := Finset.add_sum_erase s
        (fun i : Fin (α + 1) ↦ c i • (@Fin.snoc α (fun _ ↦ V) a x i)) hmem
      rw [hc, Fin.snoc_last] at hsplit
      have hx_eq : x = -(c (Fin.last α))⁻¹ •
          ∑ i ∈ s.erase (Fin.last α), c i • (@Fin.snoc α (fun _ ↦ V) a x i) := by
        rw [neg_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left hsplit,
          inv_smul_smul₀ hne]
      apply hx
      rw [hx_eq]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i hi ↦ ?_)
      have hne_i : i ≠ Fin.last α := (Finset.mem_erase.mp hi).1
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne_i
      rw [Fin.snoc_castSucc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
    have hzero_sum :
        ∑ j ∈ s.preimage Fin.castSucc (Fin.castSucc_injective α).injOn,
          c j.castSucc • a j = 0 := by
      have h1 : ∑ j ∈ s.preimage Fin.castSucc (Fin.castSucc_injective α).injOn,
          c j.castSucc • a j =
          ∑ i ∈ s.erase (Fin.last α), c i • (@Fin.snoc α (fun _ ↦ V) a x i) := by
        refine Finset.sum_nbij Fin.castSucc (fun j hj ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.castSucc_injective α h) (fun i hi ↦ ?_)
          (fun j _ ↦ by simp)
        · exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, Finset.mem_preimage.mp hj⟩
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.mem_erase.mp hi).1
          exact ⟨j, Finset.mem_preimage.mpr (Finset.mem_erase.mp hi).2, rfl⟩
      rw [h1]
      by_cases hmem : Fin.last α ∈ s
      · have hsplit := Finset.add_sum_erase s
          (fun i : Fin (α + 1) ↦ c i • (@Fin.snoc α (fun _ ↦ V) a x i)) hmem
        rw [hlast hmem, zero_smul, zero_add] at hsplit
        exact hsplit.trans hc
      · rw [Finset.erase_eq_of_notMem hmem]
        exact hc
    intro i hi
    by_cases hEq : i = Fin.last α
    · subst hEq; exact hlast hi
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hEq
      exact (linearIndependent_iff'.mp ha) _ _ hzero_sum j (Finset.mem_preimage.mpr hi)

/-- Equivalence decomposing an $F$-linearly independent $(\alpha + 1)$-tuple into its initial
$F$-linearly independent $\alpha$-tuple and its last entry outside the initial span. -/
noncomputable def linearIndependentSuccEquiv (α : ℕ) :
    {b : Fin (α + 1) → V // LinearIndependent F b} ≃
      Σ a : {a : Fin α → V // LinearIndependent F a},
        {x : V // x ∉ Submodule.span F (Set.range a.1)} where
  toFun b :=
    ⟨⟨Fin.init b.1, b.2.comp Fin.castSucc (Fin.castSucc_injective α)⟩,
      ⟨b.1 (Fin.last α), by
        have hsnoc : Fin.snoc (Fin.init b.1) (b.1 (Fin.last α)) = b.1 := Fin.snoc_init_self b.1
        exact (linearIndependent_snoc_iff
          (b.2.comp Fin.castSucc (Fin.castSucc_injective α)) _).mp (hsnoc.symm ▸ b.2)⟩⟩
  invFun p := ⟨Fin.snoc p.1.1 p.2.1, (linearIndependent_snoc_iff p.1.2 p.2.1).mpr p.2.2⟩
  left_inv b := Subtype.ext (Fin.snoc_init_self b.1)
  right_inv p := by
    rcases p with ⟨⟨a, ha⟩, ⟨x, hx⟩⟩
    ext <;> simp

/-- Initial tuple component of `linearIndependentSuccEquiv`. -/
@[simp, grind =] lemma linearIndependentSuccEquiv_fst_val (α : ℕ)
    (b : {b : Fin (α + 1) → V // LinearIndependent F b}) :
    ((linearIndependentSuccEquiv (F := F) (V := V) α b).1 : Fin α → V) = Fin.init b.1 := by rfl

/-- Last entry component of `linearIndependentSuccEquiv`. -/
@[simp, grind =] lemma linearIndependentSuccEquiv_snd_val (α : ℕ)
    (b : {b : Fin (α + 1) → V // LinearIndependent F b}) :
    ((linearIndependentSuccEquiv (F := F) (V := V) α b).2 : V) = b.1 (Fin.last α) := by rfl

/-- The number of $F$-linearly independent $\alpha$-tuples in a finite-dimensional vector space
$V$ over a finite field $F$ equals $\prod_{i=0}^{\alpha-1} (|F|^{\dim_F V} - |F|^i)$. -/
theorem natCard_linearIndependent [Finite F] [FiniteDimensional F V] (α : ℕ) :
    Nat.card {a : Fin α → V // LinearIndependent F a} =
      ∏ i : Fin α, (Nat.card F ^ Module.finrank F V - Nat.card F ^ (i : ℕ)) := by
  have : Finite V := Module.finite_of_finite F
  induction α with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    have : Unique {a : Fin 0 → V // LinearIndependent F a} :=
      { default := ⟨Fin.elim0, linearIndependent_empty_type⟩
        uniq := fun ⟨a, _⟩ ↦ Subtype.ext (Subsingleton.elim _ _) }
    exact Nat.card_unique
  | succ α ih =>
    rw [Nat.card_congr (linearIndependentSuccEquiv (F := F) (V := V) α),
      Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih]
    refine (Nat.card_sigma_of_forall_card_eq fun ⟨a, ha⟩ ↦ ?_).trans (mul_comm _ _)
    rw [natCard_notMem_submodule, finrank_span_eq_card ha, Fintype.card_fin]

/-- When $\alpha \le \dim_F V$, there is at least one $F$-linearly independent $\alpha$-tuple in
$V$. -/
theorem natCard_linearIndependent_pos [Finite F] [FiniteDimensional F V] {α : ℕ}
    (hα : α ≤ Module.finrank F V) :
    0 < Nat.card {a : Fin α → V // LinearIndependent F a} := by
  rw [natCard_linearIndependent]
  refine Finset.prod_pos fun i _ ↦ Nat.sub_pos_of_lt ?_
  exact Nat.pow_lt_pow_right Finite.one_lt_card (lt_of_lt_of_le i.2 hα)

/-- The number of $F$-linearly independent $\alpha$-tuples spanning a fixed $\alpha$-dimensional
subspace $A \le V$ equals $\prod_{i=0}^{\alpha-1} (|F|^\alpha - |F|^i)$. -/
theorem natCard_linearIndependent_and_span_eq [Finite F] [FiniteDimensional F V]
    {A : Submodule F V} {α : ℕ} (hA : Module.finrank F A = α) :
    Nat.card {a : Fin α → V // LinearIndependent F a ∧ Submodule.span F (Set.range a) = A} =
      ∏ i : Fin α, (Nat.card F ^ α - Nat.card F ^ (i : ℕ)) := by
  let e : {a : Fin α → V // LinearIndependent F a ∧ Submodule.span F (Set.range a) = A} ≃
      {a : Fin α → A // LinearIndependent F a} :=
    { toFun := fun ⟨a, ha, hspan⟩ ↦
        ⟨fun i ↦ ⟨a i, hspan ▸ Submodule.subset_span (Set.mem_range_self i)⟩,
          LinearIndependent.of_comp A.subtype ha⟩
      invFun := fun ⟨a, ha⟩ ↦
        ⟨fun i ↦ (a i : V), ha.map' A.subtype (Submodule.ker_subtype A),
          Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (a i).2))
            (by
              change Module.finrank F ↥(Submodule.span F (Set.range (A.subtype ∘ a))) =
                Module.finrank F ↥A
              rw [finrank_span_eq_card (ha.map' A.subtype (Submodule.ker_subtype A)),
                Fintype.card_fin, hA])⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr e, natCard_linearIndependent, hA]

/-- The number of ordered $F$-bases of $F^\alpha$ equals
$\prod_{i=0}^{\alpha-1} (|F|^\alpha - |F|^i)$. -/
theorem natCard_basis_fin [Finite F] (α : ℕ) :
    Nat.card (Module.Basis (Fin α) F (Fin α → F)) =
      ∏ i : Fin α, (Nat.card F ^ α - Nat.card F ^ (i : ℕ)) := by
  cases α with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    have : Unique (Module.Basis (Fin 0) F (Fin 0 → F)) :=
      { default := Pi.basisFun F (Fin 0)
        uniq := fun b ↦ by ext i; exact i.elim0 }
    exact Nat.card_unique
  | succ α =>
    have : Nonempty (Fin (α + 1)) := ⟨0⟩
    let e : Module.Basis (Fin (α + 1)) F (Fin (α + 1) → F) ≃
        {a : Fin (α + 1) → (Fin (α + 1) → F) // LinearIndependent F a} :=
      { toFun := fun b ↦ ⟨b, b.linearIndependent⟩
        invFun := fun ⟨a, ha⟩ ↦
          basisOfLinearIndependentOfCardEqFinrank ha (by simp)
        left_inv := fun b ↦ by ext i; simp
        right_inv := fun ⟨a, ha⟩ ↦ by ext i; simp }
    rw [Nat.card_congr e, natCard_linearIndependent, Module.finrank_fin_fun]

/-- Counting $F$-linearly independent $\alpha$-tuples whose span satisfies a predicate $P$ factors
as the constant fiber cardinality $|\mathrm{Basis}_F(\mathrm{Fin}\,\alpha, F^\alpha)|$ times the
number of $\alpha$-dimensional subspaces satisfying $P$. -/
theorem natCard_linearIndependent_and_pred_eq [Finite F] [FiniteDimensional F V] (α : ℕ)
    (P : Submodule F V → Prop) :
    Nat.card {a : Fin α → V // LinearIndependent F a ∧ P (Submodule.span F (Set.range a))} =
      Nat.card (Module.Basis (Fin α) F (Fin α → F)) *
        Nat.card {A : Submodule F V // Module.finrank F A = α ∧ P A} := by
  have : Finite V := Module.finite_of_finite F
  let f : {a : Fin α → V // LinearIndependent F a ∧ P (Submodule.span F (Set.range a))} →
      {A : Submodule F V // Module.finrank F A = α ∧ P A} :=
    fun ⟨a, ha, hP⟩ ↦ ⟨Submodule.span F (Set.range a), by
      rw [finrank_span_eq_card ha, Fintype.card_fin], hP⟩
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f)]
  refine Nat.card_sigma_of_forall_card_eq fun ⟨A, hAdim, hAP⟩ ↦ ?_
  let efib : {x // f x = ⟨A, hAdim, hAP⟩} ≃
      {a : Fin α → V // LinearIndependent F a ∧ Submodule.span F (Set.range a) = A} :=
    { toFun := fun ⟨⟨a, ha, _⟩, hfeq⟩ ↦ ⟨a, ha, congrArg Subtype.val hfeq⟩
      invFun := fun ⟨a, ha, hspan⟩ ↦ ⟨⟨a, ha, hspan.symm ▸ hAP⟩, Subtype.ext hspan⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Nat.card_congr efib, natCard_linearIndependent_and_span_eq hAdim, natCard_basis_fin]

/-- **Uniform Grassmannian fiber pushforward**: for $\alpha \le \dim_F V$ and any predicate $P$ on
subspaces of $V$, the uniform probability over $F$-linearly independent $\alpha$-tuples that
$\mathrm{span}_F(\mathrm{range}\,a)$ satisfies $P$ equals the uniform probability over
$\alpha$-dimensional subspaces of $V$ satisfying $P$. -/
theorem natCard_linearIndependent_div_eq_finrank_div_qBinom [Finite F] [FiniteDimensional F V]
    {α : ℕ} (hα : α ≤ Module.finrank F V) (P : Submodule F V → Prop) :
    (Nat.card {a : Fin α → V // LinearIndependent F a ∧
        P (Submodule.span F (Set.range a))} : ℚ) /
      (Nat.card {a : Fin α → V // LinearIndependent F a} : ℚ) =
    (Nat.card {A : Submodule F V // Module.finrank F A = α ∧ P A} : ℚ) /
      (qBinom (Nat.card F) (Module.finrank F V) α : ℚ) := by
  have hbase := natCard_linearIndependent_and_pred_eq (F := F) (V := V) α (fun _ ↦ True)
  simp only [and_true] at hbase
  rw [Submodule.natCard_finrank_eq] at hbase
  rw [natCard_linearIndependent_and_pred_eq α P, hbase]
  have hfib_pos : 0 < Nat.card (Module.Basis (Fin α) F (Fin α → F)) := by
    rw [natCard_basis_fin]
    exact Finset.prod_pos fun i _ ↦ Nat.sub_pos_of_lt (Nat.pow_lt_pow_right Finite.one_lt_card i.2)
  have hqB_pos : 0 < qBinom (Nat.card F) (Module.finrank F V) α := Nat.qBinom_pos (Nat.card F) hα
  have hden1 : ((Nat.card (Module.Basis (Fin α) F (Fin α → F)) *
      qBinom (Nat.card F) (Module.finrank F V) α : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (mul_pos hfib_pos hqB_pos).ne'
  have hden2 : ((qBinom (Nat.card F) (Module.finrank F V) α : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast hqB_pos.ne'
  have hqB_cast : qBinom (Nat.card F : ℚ) (Module.finrank F V) α =
      ((qBinom (Nat.card F) (Module.finrank F V) α : ℕ) : ℚ) := by
    simpa using ((Nat.castRingHom ℚ).map_qBinom (Nat.card F) (Module.finrank F V) α).symm
  rw [hqB_cast, div_eq_div_iff hden1 hden2]
  push_cast
  ring

end LinearIndependentCount

end Papers.arxiv_2607_16890
