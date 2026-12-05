module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan X. Fang, Junwei Lu, Eran Nevo, Yuan
   Yao, Hailun Zheng, "Unimodality of Independence Polynomials for Sufficiently Large Forests",
   arXiv:2609.20961, https://arxiv.org/abs/2609.20961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20961.GraphSubsets

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Bipartite Variance Bounds and Forest Characteristic Function Decay

Conditional-independence identities and lower bounds for the hard-core model on bipartite graphs
and forests, obtained by conditioning on the intersection of the random independent set with one
color class of a bipartition.

## Main declarations

- `Papers.arxiv_2609_20961.availVertices`: vertices of one color class `L` that have no neighbor
  in a subset `J` of the opposite color class.
- `Papers.arxiv_2609_20961.inhomogPartitionFun`: inhomogeneous hard-core partition function
  $Z_G(s, \lambda)$ with fugacity $s$ on $L$ and fugacity $\lambda$ on $R$.
- `Papers.arxiv_2609_20961.bipartite_hardCoreVar_ge_mean_div`: bipartite variance-mean
  inequality $\sigma^2 \ge \mu / (2 (1 + \lambda))$.
- `Papers.arxiv_2609_20961.acyclic_hardCoreVar_ge_linear`,
  `Papers.arxiv_2609_20961.exists_acyclic_hardCoreVar_lower_bound`: linear variance lower bound
  $\sigma^2 \ge \lambda n / (2 (1 + \lambda)^4) \ge c n$ for finite forests.
- `Papers.arxiv_2609_20961.cond_charFun_modulus_eq`,
  `Papers.arxiv_2609_20961.inhomogPartitionFun_ratio_eq`,
  `Papers.arxiv_2609_20961.exists_forest_charFun_bound`: conditional modulus identity,
  inhomogeneous partition ratio identity, and uniform characteristic function decay
  $|\mathbb{E}_\lambda e^{i t X}| \le \exp(-c n \sin^2(t / 2))$ on $K = [1/4, 12]$.

## Source correspondence

- `tree_unimodality_edited.tex` (`arXiv:2609.20961`), Section 5
  (, Equation ), Section 6 (,
  Lemma 6.1 , Equations , ,
  ), and Section 7 (, Equation
  ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20961

open MeasureTheory ProbabilityTheory SimpleGraph

/-! ### 1. Bipartitions, Available Vertices, and Fiber Sums -/

/-- Available vertices in `L` having no neighbor in `J`, i.e.,
$\{v \in L : N_G(v) \cap J = \emptyset\}$. -/
noncomputable def availVertices {V : Type*} [Fintype V] (G : SimpleGraph V)
    (L J : Finset V) : Finset V :=
  setToFinset {v ∈ (L : Set V) | Disjoint (G.neighborSet v) (J : Set V)}

/-- Definitional unfolding of `availVertices`. -/
lemma availVertices_def {V : Type*} [Fintype V] (G : SimpleGraph V) (L J : Finset V) :
    availVertices G L J =
      setToFinset {v ∈ (L : Set V) | Disjoint (G.neighborSet v) (J : Set V)} := by rfl

/-- Membership characterization for `availVertices`. -/
@[simp]
lemma mem_availVertices {V : Type*} [Fintype V] {G : SimpleGraph V} {L J : Finset V} {v : V} :
    v ∈ availVertices G L J ↔ v ∈ L ∧ Disjoint (G.neighborSet v) (J : Set V) := by
  rw [availVertices_def, mem_setToFinset]
  simp

private lemma availVertices_subset_left {V : Type*} [Fintype V] (G : SimpleGraph V)
    (L J : Finset V) : availVertices G L J ⊆ L :=
  fun _ hv ↦ (mem_availVertices.mp hv).1

private lemma availVertices_anti_right {V : Type*} [Fintype V] (G : SimpleGraph V) (L : Finset V)
    {J₁ J₂ : Finset V} (hJ : J₁ ⊆ J₂) :
    availVertices G L J₂ ⊆ availVertices G L J₁ := by
  intro v hv
  obtain ⟨hvL, hdisj⟩ := mem_availVertices.mp hv
  exact mem_availVertices.mpr ⟨hvL, hdisj.mono_right (Finset.coe_subset.mpr hJ)⟩

private lemma exists_finset_isBipartiteWith {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsBipartite) :
    ∃ L R : Finset V, G.IsBipartiteWith (L : Set V) (R : Set V) ∧
      (L : Set V) ∪ (R : Set V) = Set.univ := by
  classical
  cases nonempty_fintype V
  obtain ⟨f⟩ := hG
  refine ⟨Finset.univ.filter (fun v ↦ f v = 0), Finset.univ.filter (fun v ↦ f v = 1), ?_, ?_⟩
  · refine ⟨?_, fun u v hadj ↦ ?_⟩
    · rw [Finset.disjoint_coe, Finset.disjoint_filter]
      intro v _ h0 h1
      exact zero_ne_one (h0.symm.trans h1)
    · have hne : f u ≠ f v := f.valid hadj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      match hu : f u, hv : f v with
      | 0, 0 => exact False.elim (hne (hu.trans hv.symm))
      | 0, 1 => exact Or.inl ⟨rfl, rfl⟩
      | 1, 0 => exact Or.inr ⟨rfl, rfl⟩
      | 1, 1 => exact False.elim (hne (hu.trans hv.symm))
  · ext v
    simp only [Set.mem_union, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_univ, iff_true]
    match f v with
    | 0 => left; rfl
    | 1 => right; rfl

private lemma finset_union_univ_of_coe {V : Type*} [Fintype V] [DecidableEq V] {L R : Finset V}
    (hunion : (L : Set V) ∪ (R : Set V) = Set.univ) : L ∪ R = Finset.univ := by
  rw [← Finset.coe_inj, Finset.coe_union, Finset.coe_univ, hunion]

private lemma exists_finset_isBipartiteWith_half_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) :
    ∃ L R : Finset V, G.IsBipartiteWith (L : Set V) (R : Set V) ∧
      (L : Set V) ∪ (R : Set V) = Set.univ ∧ Fintype.card V ≤ 2 * L.card := by
  obtain ⟨L, R, hbip, hunion⟩ := exists_finset_isBipartiteWith hG
  have hsum : L.card + R.card = Fintype.card V := by
    classical
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_coe.mp hbip.disjoint),
      finset_union_univ_of_coe hunion, Finset.card_univ]
  by_cases hL : Fintype.card V ≤ 2 * L.card
  · exact ⟨L, R, hbip, hunion, hL⟩
  · exact ⟨R, L, hbip.symm, by rw [Set.union_comm, hunion], by omega⟩

private lemma isBipartiteWith_indep_left {V : Type*} {G : SimpleGraph V} {s t : Set V}
    (hbip : G.IsBipartiteWith s t) : G.IsIndepSet s := by
  intro u hu v hv _ hadj
  exact Set.disjoint_left.mp hbip.disjoint hv (hbip.mem_of_mem_adj hu hadj)

private lemma isBipartiteWith_card_inter_add {V : Type*} [DecidableEq V]
    {L R : Finset V} (hdisj : Disjoint L R) (hunion : (L : Set V) ∪ (R : Set V) = Set.univ)
    (I : Finset V) : (I ∩ R).card + (I ∩ L).card = I.card := by
  have hsub : I ⊆ R ∪ L := fun x _ ↦ by
    have hx : x ∈ (L : Set V) ∪ (R : Set V) := hunion.symm ▸ Set.mem_univ x
    simpa [Finset.mem_union, or_comm] using hx
  rw [← Finset.card_union_of_disjoint
    (hdisj.symm.mono Finset.inter_subset_right Finset.inter_subset_right),
    ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]

private theorem sum_indepFinsets_eq_sum_bipartition {M : Type*} [AddCommMonoid M]
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {L R : Finset V}
    (hbip : G.IsBipartiteWith (L : Set V) (R : Set V))
    (hunion : (L : Set V) ∪ (R : Set V) = Set.univ) (g : Finset V → Finset V → M) :
    ∑ I ∈ G.indepFinsets, g (I ∩ R) (I ∩ L) =
      ∑ J ∈ R.powerset, ∑ K ∈ (availVertices G L J).powerset, g J K := by
  have hL : G.IsIndepSet (L : Set V) := isBipartiteWith_indep_left hbip
  have hR : G.IsIndepSet (R : Set V) := isBipartiteWith_indep_left hbip.symm
  have hdisj : Disjoint L R := Finset.disjoint_coe.mp hbip.disjoint
  rw [← Finset.sum_sigma R.powerset (fun J ↦ (availVertices G L J).powerset)
    (fun p ↦ g p.1 p.2)]
  refine Finset.sum_nbij' (fun I ↦ ⟨I ∩ R, I ∩ L⟩) (fun p ↦ p.1 ∪ p.2)
    (fun I hI ↦ ?_) (fun p hp ↦ ?_) (fun I _ ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
  · have hIi : G.IsIndepSet (I : Set V) := (G.mem_indepFinsets I).mp hI
    refine Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr fun v hv ↦ ?_⟩
    obtain ⟨hvI, hvL⟩ := Finset.mem_inter.mp hv
    refine mem_availVertices.mpr ⟨hvL, Set.disjoint_left.mpr fun w hadj hw ↦ ?_⟩
    have hwI : w ∈ I := (Finset.mem_inter.mp hw).1
    exact hIi hvI hwI (G.ne_of_adj hadj) hadj
  · obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
    have hJ : p.1 ⊆ R := Finset.mem_powerset.mp hp1
    have hK : p.2 ⊆ availVertices G L p.1 := Finset.mem_powerset.mp hp2
    rw [G.mem_indepFinsets]
    intro x hx y hy hxy hadj
    rcases Finset.mem_union.mp hx with hx1 | hx2 <;>
      rcases Finset.mem_union.mp hy with hy1 | hy2
    · exact hR (hJ hx1) (hJ hy1) hxy hadj
    · exact Set.disjoint_left.mp (mem_availVertices.mp (hK hy2)).2 hadj.symm hx1
    · exact Set.disjoint_left.mp (mem_availVertices.mp (hK hx2)).2 hadj hy1
    · exact hL (availVertices_subset_left G L p.1 (hK hx2))
        (availVertices_subset_left G L p.1 (hK hy2)) hxy hadj
  · rw [← Finset.inter_union_distrib_left, Finset.union_comm R L,
      finset_union_univ_of_coe hunion, Finset.inter_univ]
  · obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
    have hJ : p.1 ⊆ R := Finset.mem_powerset.mp hp1
    have hK : p.2 ⊆ L := (Finset.mem_powerset.mp hp2).trans (availVertices_subset_left G L p.1)
    have hdK : Disjoint p.2 R := hdisj.mono_left hK
    have hdJ : Disjoint p.1 L := hdisj.symm.mono_left hJ
    cases p with
    | mk J K =>
      simp only [Sigma.mk.inj_iff]
      refine ⟨?_, heq_of_eq ?_⟩
      · ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨hx, hxR⟩ ↦ hx.resolve_right (Finset.disjoint_left.mp hdK · hxR),
          fun hx ↦ ⟨Or.inl hx, hJ hx⟩⟩
      · ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨hx, hxL⟩ ↦ hx.resolve_left (Finset.disjoint_left.mp hdJ · hxL),
          fun hx ↦ ⟨Or.inr hx, hK hx⟩⟩

/-! ### 2. Powerset Binomial Moment Identities and Degree Convexity -/

private lemma sum_powerset_pow_card {R : Type*} [CommSemiring R] {α : Type*}
    (A : Finset α) (x : R) :
    ∑ K ∈ A.powerset, x ^ K.card = (1 + x) ^ A.card := by
  rw [add_comm, add_pow, Finset.sum_powerset]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hconst : ∀ K ∈ Finset.powersetCard m A, x ^ K.card = x ^ m := fun K hK ↦ by
    rw [(Finset.mem_powersetCard.mp hK).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, one_pow, mul_one,
    nsmul_eq_mul, mul_comm]

private lemma sum_powerset_insert {M : Type*} [AddCommMonoid M] {α : Type*} [DecidableEq α]
    {a : α} {A : Finset α} (ha : a ∉ A) (f : Finset α → M) :
    ∑ K ∈ (insert a A).powerset, f K =
      (∑ K ∈ A.powerset, f K) + ∑ K ∈ A.powerset, f (insert a K) := by
  rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
  · intro K₁ hK₁ K₂ hK₂ heq
    have ha₁ : a ∉ K₁ := fun h ↦ ha (Finset.mem_powerset.mp hK₁ h)
    have ha₂ : a ∉ K₂ := fun h ↦ ha (Finset.mem_powerset.mp hK₂ h)
    have heq' : (insert a K₁).erase a = (insert a K₂).erase a := congrArg (·.erase a) heq
    rwa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] at heq'
  · rw [Finset.disjoint_left]
    intro K hK₁ hK₂
    rcases Finset.mem_image.mp hK₂ with ⟨K₀, _, rfl⟩
    exact ha (Finset.mem_powerset.mp hK₁ (Finset.mem_insert_self a K₀))

private lemma sum_powerset_card_mul_pow {α : Type*} (A : Finset α) {lam : ℝ}
    (h1lam : 1 + lam ≠ 0) :
    ∑ K ∈ A.powerset, (K.card : ℝ) * lam ^ K.card =
      (A.card : ℝ) * (lam / (1 + lam)) * (1 + lam) ^ A.card := by
  classical
  induction A using Finset.induction with
  | empty => simp
  | @insert a A ha ih =>
    rw [sum_powerset_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
      pow_succ']
    have hins : ∑ K ∈ A.powerset, ((insert a K).card : ℝ) * lam ^ (insert a K).card =
        lam * (∑ K ∈ A.powerset, (K.card : ℝ) * lam ^ K.card) +
          lam * (∑ K ∈ A.powerset, lam ^ K.card) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun K hK ↦ ?_
      have haK : a ∉ K := fun h ↦ ha (Finset.mem_powerset.mp hK h)
      rw [Finset.card_insert_of_notMem haK, Nat.cast_add, Nat.cast_one, pow_succ']
      ring
    rw [hins, ih, sum_powerset_pow_card]
    field_simp [h1lam]
    ring

private lemma sum_powerset_centered_mul_pow {α : Type*} (A : Finset α) {lam : ℝ}
    (h1lam : 1 + lam ≠ 0) :
    ∑ K ∈ A.powerset, ((K.card : ℝ) - (A.card : ℝ) * (lam / (1 + lam))) * lam ^ K.card = 0 := by
  have hsplit : ∀ K ∈ A.powerset,
      ((K.card : ℝ) - (A.card : ℝ) * (lam / (1 + lam))) * lam ^ K.card =
        (K.card : ℝ) * lam ^ K.card - (A.card : ℝ) * (lam / (1 + lam)) * lam ^ K.card :=
    fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_powerset_card_mul_pow A h1lam, sum_powerset_pow_card, sub_self]

private lemma sum_powerset_centered_sq_mul_pow {α : Type*} (A : Finset α) {lam : ℝ}
    (h1lam : 1 + lam ≠ 0) :
    ∑ K ∈ A.powerset,
        ((K.card : ℝ) - (A.card : ℝ) * (lam / (1 + lam))) ^ 2 * lam ^ K.card =
      (A.card : ℝ) * (lam / (1 + lam) ^ 2) * (1 + lam) ^ A.card := by
  classical
  set p := lam / (1 + lam)
  induction A using Finset.induction with
  | empty => simp
  | @insert a A ha ih =>
    rw [sum_powerset_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
      pow_succ']
    set B := (A.card : ℝ)
    have h0 : ∑ K ∈ A.powerset, ((K.card : ℝ) - (B + 1) * p) ^ 2 * lam ^ K.card =
        (∑ K ∈ A.powerset, ((K.card : ℝ) - B * p) ^ 2 * lam ^ K.card) -
          2 * p * (∑ K ∈ A.powerset, ((K.card : ℝ) - B * p) * lam ^ K.card) +
          p ^ 2 * (∑ K ∈ A.powerset, lam ^ K.card) := by
      have hterm : ∀ K ∈ A.powerset,
          ((K.card : ℝ) - (B + 1) * p) ^ 2 * lam ^ K.card =
            ((K.card : ℝ) - B * p) ^ 2 * lam ^ K.card -
              2 * p * (((K.card : ℝ) - B * p) * lam ^ K.card) +
              p ^ 2 * lam ^ K.card := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : ∑ K ∈ A.powerset,
          (((insert a K).card : ℝ) - (B + 1) * p) ^ 2 * lam ^ (insert a K).card =
        lam * (∑ K ∈ A.powerset, ((K.card : ℝ) - B * p) ^ 2 * lam ^ K.card) +
          2 * lam * (1 - p) * (∑ K ∈ A.powerset, ((K.card : ℝ) - B * p) * lam ^ K.card) +
          lam * (1 - p) ^ 2 * (∑ K ∈ A.powerset, lam ^ K.card) := by
      have hterm : ∀ K ∈ A.powerset,
          (((insert a K).card : ℝ) - (B + 1) * p) ^ 2 * lam ^ (insert a K).card =
            lam * (((K.card : ℝ) - B * p) ^ 2 * lam ^ K.card) +
              2 * lam * (1 - p) * (((K.card : ℝ) - B * p) * lam ^ K.card) +
              lam * (1 - p) ^ 2 * lam ^ K.card := by
        intro K hK
        have haK : a ∉ K := fun h ↦ ha (Finset.mem_powerset.mp hK h)
        rw [Finset.card_insert_of_notMem haK, Nat.cast_add, Nat.cast_one, pow_succ']
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [h0, h1, ih, sum_powerset_centered_mul_pow A h1lam, sum_powerset_pow_card]
    dsimp [p]
    field_simp [h1lam]
    ring

private lemma sum_inv_one_add_pow_degree_ge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (hdeg : ∑ v ∈ S, G.degree v ≤ 2 * S.card)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (S.card : ℝ) / (1 + lam) ^ 2 ≤ ∑ v ∈ S, ((1 + lam) ^ G.degree v)⁻¹ := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · have hScard : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have h1lam : 0 < 1 + lam := by linarith
    have h1le : (1 : ℝ) ≤ 1 + lam := by linarith
    have hjensen := (convexOn_rpow_left h1lam).map_sum_le
      (t := S) (w := fun _ ↦ (S.card : ℝ)⁻¹) (p := fun v ↦ -(G.degree v : ℝ))
      (fun _ _ ↦ inv_nonneg.mpr hScard.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hScard.ne'])
      (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul] at hjensen
    have hexp_ge : (-2 : ℝ) ≤ ∑ v ∈ S, (S.card : ℝ)⁻¹ * -(G.degree v : ℝ) := by
      have hsum_cast : (∑ v ∈ S, (G.degree v : ℝ)) ≤ 2 * (S.card : ℝ) := by
        exact_mod_cast hdeg
      have heq : (∑ v ∈ S, (S.card : ℝ)⁻¹ * -(G.degree v : ℝ)) =
          -(∑ v ∈ S, (G.degree v : ℝ)) / (S.card : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_neg_distrib, inv_mul_eq_div]
      rw [heq, le_div_iff₀ hScard]
      linarith
    have hmon := Real.rpow_le_rpow_of_exponent_le h1le hexp_ge
    have hlhs : (1 + lam) ^ (-2 : ℝ) = ((1 + lam) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1lam.le, Real.rpow_natCast]
    have hrhs : (∑ v ∈ S, (S.card : ℝ)⁻¹ * (1 + lam) ^ (-(G.degree v : ℝ))) =
        (S.card : ℝ)⁻¹ * ∑ v ∈ S, ((1 + lam) ^ G.degree v)⁻¹ := by
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Real.rpow_neg h1lam.le, Real.rpow_natCast]
    have hcomb : ((1 + lam) ^ 2)⁻¹ ≤
        (S.card : ℝ)⁻¹ * ∑ v ∈ S, ((1 + lam) ^ G.degree v)⁻¹ := by
      rw [← hlhs, ← hrhs]
      exact hmon.trans hjensen
    have hmul := mul_le_mul_of_nonneg_left hcomb hScard.le
    rwa [← div_eq_mul_inv, ← mul_assoc, mul_inv_cancel₀ hScard.ne', one_mul] at hmul

/-! ### 3. Conditional Variance Lower Bounds on Bipartite Graphs and Forests -/

private lemma bipartite_hardCoreVar_ge_expected_avail {V : Type*} [Fintype V]
    {G : SimpleGraph V} {L R : Finset V} (hbip : G.IsBipartiteWith (L : Set V) (R : Set V))
    (hunion : (L : Set V) ∪ (R : Set V) = Set.univ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (lam / (1 + lam) ^ 2) *
      ((∑ J ∈ R.powerset,
          ((availVertices G L J).card : ℝ) * lam ^ J.card *
            (1 + lam) ^ (availVertices G L J).card) /
        partitionFun G lam) ≤
      hardCoreVar G lam := by
  classical
  have hdisj : Disjoint L R := Finset.disjoint_coe.mp hbip.disjoint
  have hZ : 0 < partitionFun G lam := partitionFun_pos G hlam
  have h1lam : 1 + lam ≠ 0 := by linarith
  rw [hardCoreVar_def, mul_div_assoc', div_le_div_iff_of_pos_right hZ]
  have hdecomp : ∑ I ∈ G.indepFinsets, ((I.card : ℝ) - hardCoreMean G lam) ^ 2 * lam ^ I.card =
      ∑ J ∈ R.powerset, lam ^ J.card *
        ∑ K ∈ (availVertices G L J).powerset,
          (((J.card : ℝ) + (K.card : ℝ) - hardCoreMean G lam) ^ 2 * lam ^ K.card) := by
    have hrew : ∑ I ∈ G.indepFinsets, ((I.card : ℝ) - hardCoreMean G lam) ^ 2 * lam ^ I.card =
        ∑ I ∈ G.indepFinsets,
          (((I ∩ R).card : ℝ) + ((I ∩ L).card : ℝ) - hardCoreMean G lam) ^ 2 *
            (lam ^ (I ∩ R).card * lam ^ (I ∩ L).card) := by
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      have hcard := isBipartiteWith_card_inter_add hdisj hunion I
      rw [← pow_add, hcard, ← Nat.cast_add, hcard]
    rw [hrew, sum_indepFinsets_eq_sum_bipartition hbip hunion
      (fun J K ↦ ((J.card : ℝ) + (K.card : ℝ) - hardCoreMean G lam) ^ 2 *
        (lam ^ J.card * lam ^ K.card))]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun K _ ↦ by ring
  rw [hdecomp, Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ ↦ ?_
  set A := availVertices G L J
  set p := lam / (1 + lam)
  set Δ := (J.card : ℝ) + (A.card : ℝ) * p - hardCoreMean G lam
  have hfiber : ((A.card : ℝ) * (lam / (1 + lam) ^ 2) * (1 + lam) ^ A.card) ≤
      ∑ K ∈ A.powerset,
        (((J.card : ℝ) + (K.card : ℝ) - hardCoreMean G lam) ^ 2 * lam ^ K.card) := by
    have hexp : ∑ K ∈ A.powerset,
          (((J.card : ℝ) + (K.card : ℝ) - hardCoreMean G lam) ^ 2 * lam ^ K.card) =
        (∑ K ∈ A.powerset, ((K.card : ℝ) - (A.card : ℝ) * p) ^ 2 * lam ^ K.card) +
          2 * Δ * (∑ K ∈ A.powerset, ((K.card : ℝ) - (A.card : ℝ) * p) * lam ^ K.card) +
          Δ ^ 2 * (∑ K ∈ A.powerset, lam ^ K.card) := by
      have hterm : ∀ K ∈ A.powerset,
          ((J.card : ℝ) + (K.card : ℝ) - hardCoreMean G lam) ^ 2 * lam ^ K.card =
            ((K.card : ℝ) - (A.card : ℝ) * p) ^ 2 * lam ^ K.card +
              2 * Δ * (((K.card : ℝ) - (A.card : ℝ) * p) * lam ^ K.card) +
              Δ ^ 2 * lam ^ K.card := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexp, sum_powerset_centered_sq_mul_pow A h1lam, sum_powerset_centered_mul_pow A h1lam,
      sum_powerset_pow_card, mul_zero, add_zero]
    have hnonneg : 0 ≤ Δ ^ 2 * (1 + lam) ^ A.card :=
      mul_nonneg (sq_nonneg Δ) (pow_nonneg (by linarith) A.card)
    linarith
  calc
    lam / (1 + lam) ^ 2 * ((A.card : ℝ) * lam ^ J.card * (1 + lam) ^ A.card) =
        lam ^ J.card * ((A.card : ℝ) * (lam / (1 + lam) ^ 2) * (1 + lam) ^ A.card) := by ring
    _ ≤ lam ^ J.card *
          ∑ K ∈ A.powerset,
            (((J.card : ℝ) + (K.card : ℝ) - hardCoreMean G lam) ^ 2 * lam ^ K.card) :=
      mul_le_mul_of_nonneg_left hfiber (pow_nonneg hlam J.card)

private lemma bipartite_hardCoreVar_ge_inter_mean {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L R : Finset V} (hbip : G.IsBipartiteWith (L : Set V) (R : Set V))
    (hunion : (L : Set V) ∪ (R : Set V) = Set.univ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (∑ I ∈ G.indepFinsets, ((I ∩ L).card : ℝ) * lam ^ I.card) /
        ((1 + lam) * partitionFun G lam) ≤
      hardCoreVar G lam := by
  have hdisj : Disjoint L R := Finset.disjoint_coe.mp hbip.disjoint
  have h1lam : 1 + lam ≠ 0 := by linarith
  have hsum : ∑ I ∈ G.indepFinsets, ((I ∩ L).card : ℝ) * lam ^ I.card =
      (lam / (1 + lam)) *
        ∑ J ∈ R.powerset,
          ((availVertices G L J).card : ℝ) * lam ^ J.card *
            (1 + lam) ^ (availVertices G L J).card := by
    have hrew : ∑ I ∈ G.indepFinsets, ((I ∩ L).card : ℝ) * lam ^ I.card =
        ∑ I ∈ G.indepFinsets,
          ((I ∩ L).card : ℝ) * (lam ^ (I ∩ R).card * lam ^ (I ∩ L).card) := by
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [← pow_add, isBipartiteWith_card_inter_add hdisj hunion I]
    rw [hrew, sum_indepFinsets_eq_sum_bipartition hbip hunion
      (fun J K ↦ (K.card : ℝ) * (lam ^ J.card * lam ^ K.card)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hinner : ∑ K ∈ (availVertices G L J).powerset,
          ((K.card : ℝ) * (lam ^ J.card * lam ^ K.card)) =
        lam ^ J.card * ∑ K ∈ (availVertices G L J).powerset, (K.card : ℝ) * lam ^ K.card := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hinner, sum_powerset_card_mul_pow _ h1lam]
    ring
  refine le_trans ?_ (bipartite_hardCoreVar_ge_expected_avail hbip hunion hlam)
  rw [hsum]
  apply le_of_eq
  field_simp [h1lam, (partitionFun_pos G hlam).ne']

/-- For any finite bipartite graph and positive fugacity $\lambda$, the hard-core variance satisfies
$\sigma^2 \ge \mu / (2 (1 + \lambda))$. -/
theorem bipartite_hardCoreVar_ge_mean_div {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) {lam : ℝ} (hlam : 0 < lam) :
    hardCoreMean G lam / (2 * (1 + lam)) ≤ hardCoreVar G lam := by
  classical
  obtain ⟨L, R, hbip, hunion⟩ := exists_finset_isBipartiteWith hG
  have hdisj : Disjoint L R := Finset.disjoint_coe.mp hbip.disjoint
  have hL := bipartite_hardCoreVar_ge_inter_mean hbip hunion hlam.le
  have hR := bipartite_hardCoreVar_ge_inter_mean hbip.symm (by rw [Set.union_comm, hunion]) hlam.le
  have htot : (∑ I ∈ G.indepFinsets, ((I ∩ L).card : ℝ) * lam ^ I.card) +
      (∑ I ∈ G.indepFinsets, ((I ∩ R).card : ℝ) * lam ^ I.card) =
      ∑ I ∈ G.indepFinsets, (I.card : ℝ) * lam ^ I.card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hcard := isBipartiteWith_card_inter_add hdisj hunion I
    rw [← add_mul, ← Nat.cast_add, Nat.add_comm, hcard]
  have hmean : hardCoreMean G lam / (2 * (1 + lam)) =
      ((∑ I ∈ G.indepFinsets, ((I ∩ L).card : ℝ) * lam ^ I.card) /
          ((1 + lam) * partitionFun G lam) +
        (∑ I ∈ G.indepFinsets, ((I ∩ R).card : ℝ) * lam ^ I.card) /
          ((1 + lam) * partitionFun G lam)) / 2 := by
    rw [← add_div, htot, hardCoreMean_def]
    have h1lam : 1 + lam ≠ 0 := by linarith
    have hZ : partitionFun G lam ≠ 0 := (partitionFun_pos G hlam.le).ne'
    field_simp [h1lam, hZ]
  linarith

private lemma expected_avail_eq_sum_absent {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L R : Finset V}
    (hbip : G.IsBipartiteWith (L : Set V) (R : Set V))
    (hunion : (L : Set V) ∪ (R : Set V) = Set.univ) (lam : ℝ) :
    (∑ J ∈ R.powerset,
        ((availVertices G L J).card : ℝ) * lam ^ J.card *
          (1 + lam) ^ (availVertices G L J).card) /
      partitionFun G lam =
      ∑ v ∈ L, hardCoreAbsentProb G lam (G.neighborFinset v : Set V) := by
  classical
  have hdisj : Disjoint L R := Finset.disjoint_coe.mp hbip.disjoint
  have hlhs : (∑ J ∈ R.powerset,
        ((availVertices G L J).card : ℝ) * lam ^ J.card *
          (1 + lam) ^ (availVertices G L J).card) =
      ∑ I ∈ G.indepFinsets, ((availVertices G L (I ∩ R)).card : ℝ) * lam ^ I.card := by
    have hrew : ∑ I ∈ G.indepFinsets, ((availVertices G L (I ∩ R)).card : ℝ) * lam ^ I.card =
        ∑ I ∈ G.indepFinsets,
          ((availVertices G L (I ∩ R)).card : ℝ) *
            (lam ^ (I ∩ R).card * lam ^ (I ∩ L).card) := by
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [← pow_add, isBipartiteWith_card_inter_add hdisj hunion I]
    rw [hrew, sum_indepFinsets_eq_sum_bipartition hbip hunion
      (fun J K ↦ ((availVertices G L J).card : ℝ) * (lam ^ J.card * lam ^ K.card))]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hinner : ∑ K ∈ (availVertices G L J).powerset,
          ((availVertices G L J).card : ℝ) * (lam ^ J.card * lam ^ K.card) =
        ((availVertices G L J).card : ℝ) * lam ^ J.card *
          ∑ K ∈ (availVertices G L J).powerset, lam ^ K.card := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hinner, sum_powerset_pow_card]
  have hcard_avail : ∀ I : Finset V,
      ((availVertices G L (I ∩ R)).card : ℝ) =
        ∑ v ∈ L, if Disjoint I (G.neighborFinset v) then (1 : ℝ) else 0 := by
    intro I
    have hfilt : availVertices G L (I ∩ R) =
        L.filter (fun v ↦ Disjoint I (G.neighborFinset v)) := by
      ext v
      simp only [mem_availVertices, Finset.mem_filter]
      refine and_congr_right fun hvL ↦ ?_
      rw [← Finset.disjoint_coe, G.coe_neighborFinset v, Set.disjoint_left, Set.disjoint_left]
      constructor
      · intro h w hwI hadj
        have hwR : w ∈ R :=
          G.isBipartiteWith_neighborFinset_subset hbip hvL ((G.mem_neighborFinset v w).mpr hadj)
        exact h hadj (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hwI, hwR⟩))
      · intro h w hadj hwIR
        exact h (Finset.mem_inter.mp hwIR).1 hadj
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hd : Disjoint I (G.neighborFinset v) <;> simp [hd]
  have hswap : (∑ I ∈ G.indepFinsets, ((availVertices G L (I ∩ R)).card : ℝ) * lam ^ I.card) =
      ∑ v ∈ L, ∑ I ∈ G.indepFinsets with Disjoint I (G.neighborFinset v), lam ^ I.card := by
    simp_rw [hcard_avail, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    by_cases hd : Disjoint I (G.neighborFinset v) <;> simp [hd]
  rw [hlhs, hswap, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [hardCoreAbsentProb_eq_filter]

private lemma bipartite_hardCoreVar_ge_sum_inv_pow_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBipartite) {lam : ℝ} (hlam : 0 ≤ lam) :
    (lam / (2 * (1 + lam) ^ 2)) * ∑ v : V, ((1 + lam) ^ G.degree v)⁻¹ ≤
      hardCoreVar G lam := by
  classical
  obtain ⟨L, R, hbip, hunion⟩ := exists_finset_isBipartiteWith hG
  have hside : ∀ {A B : Finset V}, G.IsBipartiteWith (A : Set V) (B : Set V) →
      (A : Set V) ∪ (B : Set V) = Set.univ →
      (lam / (1 + lam) ^ 2) * ∑ v ∈ A, ((1 + lam) ^ G.degree v)⁻¹ ≤ hardCoreVar G lam := by
    intro A B hAB hAB_union
    have h1 := bipartite_hardCoreVar_ge_expected_avail hAB hAB_union hlam
    rw [expected_avail_eq_sum_absent hAB hAB_union lam] at h1
    refine le_trans ?_ h1
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ ?_)
      (div_nonneg hlam (sq_nonneg _))
    rw [← G.card_neighborFinset_eq_degree v]
    exact absence_prob_ge G hlam (G.neighborFinset v)
  have hL := hside hbip hunion
  have hR := hside hbip.symm (by rw [Set.union_comm, hunion])
  have hunion : (∑ v : V, ((1 + lam) ^ G.degree v)⁻¹) =
      (∑ v ∈ L, ((1 + lam) ^ G.degree v)⁻¹) + ∑ v ∈ R, ((1 + lam) ^ G.degree v)⁻¹ := by
    rw [← finset_union_univ_of_coe hunion, Finset.sum_union (Finset.disjoint_coe.mp hbip.disjoint)]
  have havg : (lam / (2 * (1 + lam) ^ 2)) * ∑ v : V, ((1 + lam) ^ G.degree v)⁻¹ =
      ((lam / (1 + lam) ^ 2) * (∑ v ∈ L, ((1 + lam) ^ G.degree v)⁻¹) +
        (lam / (1 + lam) ^ 2) * (∑ v ∈ R, ((1 + lam) ^ G.degree v)⁻¹)) / 2 := by
    rw [hunion]
    have h1lam : 1 + lam ≠ 0 := by linarith
    field_simp [h1lam]
  linarith

/-- For any finite forest $F$ on $n$ vertices and positive fugacity $\lambda$, the hard-core
variance satisfies $\sigma^2 \ge \lambda n / (2 (1 + \lambda)^4)$. -/
theorem acyclic_hardCoreVar_ge_linear {V : Type*} [Fintype V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) {lam : ℝ} (hlam : 0 < lam) :
    lam * (Fintype.card V : ℝ) / (2 * (1 + lam) ^ 4) ≤ hardCoreVar F lam := by
  classical
  have hdeg : ∑ v ∈ (Finset.univ : Finset V), F.degree v ≤
      2 * (Finset.univ : Finset V).card := by
    simpa [Finset.card_univ] using acyclic_sum_degree_le_two_mul_card hF
  have hjensen := sum_inv_one_add_pow_degree_ge F Finset.univ hdeg hlam.le
  rw [Finset.card_univ] at hjensen
  have hvar := bipartite_hardCoreVar_ge_sum_inv_pow_degree hF.isBipartite hlam.le
  refine le_trans ?_ hvar
  have hnonneg : 0 ≤ lam / (2 * (1 + lam) ^ 2) :=
    div_nonneg hlam.le (mul_nonneg zero_le_two (sq_nonneg _))
  calc
    lam * (Fintype.card V : ℝ) / (2 * (1 + lam) ^ 4) =
        (lam / (2 * (1 + lam) ^ 2)) * ((Fintype.card V : ℝ) / (1 + lam) ^ 2) := by
      have h1 : 1 + lam ≠ 0 := by linarith
      field_simp [h1]
    _ ≤ (lam / (2 * (1 + lam) ^ 2)) * ∑ v : V, ((1 + lam) ^ F.degree v)⁻¹ :=
      mul_le_mul_of_nonneg_left hjensen hnonneg

/-- Uniform linear lower bound $\sigma^2 \ge c n$ for the hard-core variance of finite forests over
all fugacities in `fugacityInterval`. -/
theorem exists_acyclic_hardCoreVar_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type*} [Fintype V] (F : SimpleGraph V),
      F.IsAcyclic → ∀ lam ∈ fugacityInterval,
        c * (Fintype.card V : ℝ) ≤ hardCoreVar F lam := by
  refine ⟨1 / (8 * 13 ^ 4 : ℝ), by norm_num, fun {V} _ F hF lam hlam ↦ ?_⟩
  obtain ⟨hlow, hhigh⟩ := mem_fugacityInterval.mp hlam
  have hpos : 0 < lam := by linarith
  refine le_trans ?_ (acyclic_hardCoreVar_ge_linear hF hpos)
  have hpow : (1 + lam) ^ 4 ≤ (13 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 4
  have hden : 0 < 2 * (1 + lam) ^ 4 := mul_pos zero_lt_two (pow_pos (by linarith) 4)
  have hcoef : (1 / (8 * 13 ^ 4 : ℝ)) ≤ lam / (2 * (1 + lam) ^ 4) := by
    rw [div_le_div_iff₀ (by norm_num) hden]
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (Fintype.card V))
  simpa [div_mul_eq_mul_div] using hmul

/-! ### 4. Inhomogeneous Partition Function and Forest Characteristic Function Bound -/

/-- Inhomogeneous hard-core partition function of `G` assigning fugacity `s` to vertices in `L`
and fugacity `lam` to vertices in `R`. -/
noncomputable def inhomogPartitionFun {V : Type*} [Fintype V] (G : SimpleGraph V)
    (L R : Finset V) (s lam : ℝ) : ℝ :=
  ∑ I ∈ G.indepFinsets,
    s ^ ((I : Set V) ∩ (L : Set V)).ncard * lam ^ ((I : Set V) ∩ (R : Set V)).ncard

/-- Definitional unfolding of `inhomogPartitionFun`. -/
lemma inhomogPartitionFun_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (L R : Finset V) (s lam : ℝ) :
    inhomogPartitionFun G L R s lam =
      ∑ I ∈ G.indepFinsets,
        s ^ ((I : Set V) ∩ (L : Set V)).ncard *
          lam ^ ((I : Set V) ∩ (R : Set V)).ncard := by
  rfl

/-- At equal fugacities on a vertex partition, `inhomogPartitionFun` recovers `partitionFun`. -/
theorem inhomogPartitionFun_self {V : Type*} [Fintype V] (G : SimpleGraph V)
    {L R : Finset V} (hdisj : Disjoint L R) (hunion : (L : Set V) ∪ (R : Set V) = Set.univ)
    (lam : ℝ) :
    inhomogPartitionFun G L R lam lam = partitionFun G lam := by
  classical
  have hfunion := finset_union_univ_of_coe hunion
  rw [inhomogPartitionFun_def, partitionFun_def]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← Finset.coe_inter, ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset,
    ← pow_add, ← Finset.card_union_of_disjoint
      (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right),
    ← Finset.inter_union_distrib_left, hfunion, Finset.inter_univ]

/-- Fiber evaluation of `inhomogPartitionFun` over subsets of `R` on a bipartition `L, R`. -/
theorem inhomogPartitionFun_eq_sum_powerset {V : Type*} [Fintype V] (G : SimpleGraph V)
    {L R : Finset V} (hL : G.IsIndepSet (L : Set V)) (hR : G.IsIndepSet (R : Set V))
    (hdisj : Disjoint L R) (hunion : (L : Set V) ∪ (R : Set V) = Set.univ) (s lam : ℝ) :
    inhomogPartitionFun G L R s lam =
      ∑ J ∈ R.powerset, lam ^ J.card * (1 + s) ^ (availVertices G L J).card := by
  classical
  have hbip : G.IsBipartiteWith (L : Set V) (R : Set V) := by
    refine ⟨Finset.disjoint_coe.mpr hdisj, fun {u v} hadj ↦ ?_⟩
    have hu_univ : u ∈ (L : Set V) ∪ (R : Set V) := hunion.symm ▸ Set.mem_univ u
    have hv_univ : v ∈ (L : Set V) ∪ (R : Set V) := hunion.symm ▸ Set.mem_univ v
    rcases hu_univ with huL | huR <;> rcases hv_univ with hvL | hvR
    · exact False.elim (hL huL hvL hadj.ne hadj)
    · exact Or.inl ⟨huL, hvR⟩
    · exact Or.inr ⟨huR, hvL⟩
    · exact False.elim (hR huR hvR hadj.ne hadj)
  rw [inhomogPartitionFun_def]
  have hncard : ∑ I ∈ G.indepFinsets,
        s ^ ((I : Set V) ∩ (L : Set V)).ncard * lam ^ ((I : Set V) ∩ (R : Set V)).ncard =
      ∑ I ∈ G.indepFinsets, s ^ (I ∩ L).card * lam ^ (I ∩ R).card := by
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [← Finset.coe_inter, ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset]
  rw [hncard, sum_indepFinsets_eq_sum_bipartition hbip hunion
    (fun J K ↦ s ^ K.card * lam ^ J.card)]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hinner : (∑ K ∈ (availVertices G L J).powerset, s ^ K.card * lam ^ J.card) =
      lam ^ J.card * ∑ K ∈ (availVertices G L J).powerset, s ^ K.card := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hinner, sum_powerset_pow_card]

/-- Expectation of $h^{|A(J)|}$ expressed as a ratio of inhomogeneous partition functions at
$\tau = (1 + \lambda) h - 1$ and $\lambda$. -/
theorem inhomogPartitionFun_ratio_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    {L R : Finset V} (hL : G.IsIndepSet (L : Set V)) (hR : G.IsIndepSet (R : Set V))
    (hdisj : Disjoint L R) (hunion : (L : Set V) ∪ (R : Set V) = Set.univ) (lam h : ℝ) :
    (∑ J ∈ R.powerset,
        lam ^ J.card * (1 + lam) ^ (availVertices G L J).card *
          h ^ (availVertices G L J).card) /
      partitionFun G lam =
    inhomogPartitionFun G L R ((1 + lam) * h - 1) lam /
      inhomogPartitionFun G L R lam lam := by
  rw [inhomogPartitionFun_self G hdisj hunion lam,
    inhomogPartitionFun_eq_sum_powerset G hL hR hdisj hunion]
  congr 1
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have htau : 1 + ((1 + lam) * h - 1) = (1 + lam) * h := by ring
  rw [htau, mul_pow, mul_assoc]

private lemma norm_one_add_mul_exp_I_sq (lam t : ℝ) :
    ‖(1 : ℂ) + (lam : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ^ 2 =
      (1 + lam) ^ 2 - 4 * lam * Real.sin (t / 2) ^ 2 := by
  have hexp : (1 : ℂ) + (lam : ℂ) * Complex.exp ((t : ℂ) * Complex.I) =
      ((1 + lam * Real.cos t : ℝ) : ℂ) + ((lam * Real.sin t : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have ht : t = t / 2 + t / 2 := by ring
    conv_lhs => rw [ht, Real.cos_add]
    have hcs := Real.cos_sq' (t / 2)
    linarith
  rw [Complex.sq_norm, hexp, Complex.normSq_add_mul_I]
  have hpyth := Real.cos_sq_add_sin_sq t
  calc
    (1 + lam * Real.cos t) ^ 2 + (lam * Real.sin t) ^ 2 =
        1 + 2 * lam * Real.cos t + lam ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
    _ = 1 + 2 * lam * Real.cos t + lam ^ 2 := by rw [hpyth, mul_one]
    _ = (1 + lam) ^ 2 - 4 * lam * Real.sin (t / 2) ^ 2 := by rw [hcos]; ring

/-- Modulus of the conditional characteristic function of `B` independent Bernoulli trials with
odds $\lambda$. -/
theorem cond_charFun_modulus_eq {lam : ℝ} (hlam : 0 < lam) (t : ℝ) (B : ℕ) :
    ‖(((1 : ℂ) + (lam : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) /
        (1 + (lam : ℂ))) ^ B‖ =
      (1 - 4 * lam / (1 + lam) ^ 2 * Real.sin (t / 2) ^ 2) ^ ((B : ℝ) / 2) := by
  set z : ℂ := ((1 : ℂ) + (lam : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) / (1 + (lam : ℂ))
  have h1lam_pos : 0 < 1 + lam := by linarith
  have hden_norm : ‖(1 : ℂ) + (lam : ℂ)‖ = 1 + lam := by
    rw [show (1 : ℂ) + (lam : ℂ) = ((1 + lam : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg h1lam_pos.le]
  have hz_sq : ‖z‖ ^ 2 = 1 - 4 * lam / (1 + lam) ^ 2 * Real.sin (t / 2) ^ 2 := by
    rw [norm_div, hden_norm, div_pow, norm_one_add_mul_exp_I_sq]
    field_simp [h1lam_pos.ne']
  rw [← hz_sq, ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]
  have h2B : ((2 : ℕ) : ℝ) * ((B : ℝ) / 2) = (B : ℝ) := by push_cast; ring
  rw [h2B, Real.rpow_natCast, norm_pow]

private lemma inhomogPartitionFun_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    {L R : Finset V} (hbip : G.IsBipartiteWith (L : Set V) (R : Set V))
    (hunion : (L : Set V) ∪ (R : Set V) = Set.univ)
    {s lam : ℝ} (hs : 0 ≤ s) (hlam : 0 ≤ lam) :
    0 < inhomogPartitionFun G L R s lam := by
  rw [inhomogPartitionFun_eq_sum_powerset G (isBipartiteWith_indep_left hbip)
    (isBipartiteWith_indep_left hbip.symm) (Finset.disjoint_coe.mp hbip.disjoint) hunion]
  have hle := Finset.single_le_sum
    (f := fun J : Finset V ↦ lam ^ J.card * (1 + s) ^ (availVertices G L J).card)
    (fun J _ ↦ mul_nonneg (pow_nonneg hlam _) (pow_nonneg (by linarith) _))
    (Finset.empty_mem_powerset R)
  refine lt_of_lt_of_le ?_ hle
  simp only [Finset.card_empty, pow_zero, one_mul]
  exact pow_pos (by linarith) _

private lemma inhomogPartitionFun_le_mul_disjoint_nhbd {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj] {L R : Finset V}
    (hbip : G.IsBipartiteWith (L : Set V) (R : Set V))
    (hunion : (L : Set V) ∪ (R : Set V) = Set.univ) {v : V} (hv : v ∈ L) {s lam : ℝ}
    (hs : 0 ≤ s) (hlam : 0 ≤ lam) :
    inhomogPartitionFun G L R s lam ≤
      (1 + lam) ^ G.degree v *
        ∑ J ∈ R.powerset with Disjoint (G.neighborFinset v) J,
          lam ^ J.card * (1 + s) ^ (availVertices G L J).card := by
  set N := G.neighborFinset v
  set R' := R \ N
  have hNR : N ⊆ R := G.isBipartiteWith_neighborFinset_subset hbip hv
  have hdRN : Disjoint R' N := Finset.sdiff_disjoint
  have huRN : R' ∪ N = R := Finset.sdiff_union_of_subset hNR
  have hfilt_eq : (R.powerset.filter fun J ↦ Disjoint N J) = R'.powerset := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_powerset, R']
    rw [Finset.subset_sdiff, and_congr_right_iff]
    intro _
    exact disjoint_comm
  rw [inhomogPartitionFun_eq_sum_powerset G (isBipartiteWith_indep_left hbip)
    (isBipartiteWith_indep_left hbip.symm) (Finset.disjoint_coe.mp hbip.disjoint) hunion,
    hfilt_eq]
  have hbij : (∑ J ∈ R.powerset, lam ^ J.card * (1 + s) ^ (availVertices G L J).card) =
      ∑ J₀ ∈ R'.powerset, ∑ J₁ ∈ N.powerset,
        lam ^ J₀.card * lam ^ J₁.card * (1 + s) ^ (availVertices G L (J₀ ∪ J₁)).card := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun J ↦ (J ∩ R', J ∩ N)) (fun p ↦ p.1 ∪ p.2)
      (fun J _ ↦ Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩)
      (fun p hp ↦ ?_) (fun J hJ ↦ ?_) (fun p hp ↦ ?_) (fun J hJ ↦ ?_)
    · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      exact Finset.mem_powerset.mpr (huRN ▸ Finset.union_subset_union
        (Finset.mem_powerset.mp hp1) (Finset.mem_powerset.mp hp2))
    · have hJR : J ⊆ R := Finset.mem_powerset.mp hJ
      rw [← Finset.inter_union_distrib_left, huRN, Finset.inter_eq_left.mpr hJR]
    · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      have h1 : p.1 ⊆ R' := Finset.mem_powerset.mp hp1
      have h2 : p.2 ⊆ N := Finset.mem_powerset.mp hp2
      have hd1 : Disjoint p.2 R' := (hdRN.mono_right h2).symm
      have hd2 : Disjoint p.1 N := hdRN.mono_left h1
      ext x <;> simp only [Finset.mem_inter, Finset.mem_union]
      · exact ⟨fun ⟨hx, hxR'⟩ ↦ hx.resolve_right (Finset.disjoint_left.mp hd1 · hxR'),
          fun hx ↦ ⟨Or.inl hx, h1 hx⟩⟩
      · exact ⟨fun ⟨hx, hxN⟩ ↦ hx.resolve_left (Finset.disjoint_left.mp hd2 · hxN),
          fun hx ↦ ⟨Or.inr hx, h2 hx⟩⟩
    · have hJR : J ⊆ R := Finset.mem_powerset.mp hJ
      have huJ : (J ∩ R') ∪ (J ∩ N) = J := by
        rw [← Finset.inter_union_distrib_left, huRN, Finset.inter_eq_left.mpr hJR]
      have hdJ : Disjoint (J ∩ R') (J ∩ N) :=
        hdRN.mono Finset.inter_subset_right Finset.inter_subset_right
      rw [huJ, ← pow_add, ← Finset.card_union_of_disjoint hdJ, huJ]
  rw [hbij]
  have hle_sum : (∑ J₀ ∈ R'.powerset, ∑ J₁ ∈ N.powerset,
        lam ^ J₀.card * lam ^ J₁.card * (1 + s) ^ (availVertices G L (J₀ ∪ J₁)).card) ≤
      ∑ J₀ ∈ R'.powerset, ∑ J₁ ∈ N.powerset,
        lam ^ J₁.card * (lam ^ J₀.card * (1 + s) ^ (availVertices G L J₀).card) := by
    refine Finset.sum_le_sum fun J₀ _ ↦ Finset.sum_le_sum fun J₁ _ ↦ ?_
    have hcard_le : (availVertices G L (J₀ ∪ J₁)).card ≤ (availVertices G L J₀).card :=
      Finset.card_le_card (availVertices_anti_right G L Finset.subset_union_left)
    have hpow_le : (1 + s) ^ (availVertices G L (J₀ ∪ J₁)).card ≤
        (1 + s) ^ (availVertices G L J₀).card :=
      pow_le_pow_right₀ (by linarith) hcard_le
    calc
      lam ^ J₀.card * lam ^ J₁.card * (1 + s) ^ (availVertices G L (J₀ ∪ J₁)).card ≤
          lam ^ J₀.card * lam ^ J₁.card * (1 + s) ^ (availVertices G L J₀).card :=
        mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (pow_nonneg hlam _) (pow_nonneg hlam _))
      _ = lam ^ J₁.card * (lam ^ J₀.card * (1 + s) ^ (availVertices G L J₀).card) := by ring
  refine le_trans hle_sum (le_of_eq ?_)
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_powerset_pow_card, G.card_neighborFinset_eq_degree v]

private lemma hasDerivAt_inhomogPartitionFun_left {V : Type*} [Fintype V] {G : SimpleGraph V}
    {L R : Finset V} (hbip : G.IsBipartiteWith (L : Set V) (R : Set V))
    (hunion : (L : Set V) ∪ (R : Set V) = Set.univ) {s lam : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun x ↦ inhomogPartitionFun G L R x lam)
      ((1 + s)⁻¹ *
        ∑ J ∈ R.powerset,
          ((availVertices G L J).card : ℝ) * lam ^ J.card *
            (1 + s) ^ (availVertices G L J).card) s := by
  have hfn : (fun x ↦ inhomogPartitionFun G L R x lam) =
      fun x ↦ ∑ J ∈ R.powerset, lam ^ J.card * (1 + x) ^ (availVertices G L J).card := by
    ext x
    exact inhomogPartitionFun_eq_sum_powerset G (isBipartiteWith_indep_left hbip)
      (isBipartiteWith_indep_left hbip.symm) (Finset.disjoint_coe.mp hbip.disjoint) hunion x lam
  rw [hfn]
  have h1s : 1 + s ≠ 0 := by linarith
  have hsum : HasDerivAt
      (fun x : ℝ ↦ ∑ J ∈ R.powerset, lam ^ J.card * (1 + x) ^ (availVertices G L J).card)
      (∑ J ∈ R.powerset,
        lam ^ J.card *
          (((availVertices G L J).card : ℝ) * (1 + s) ^ ((availVertices G L J).card - 1) * 1))
      s := by
    refine HasDerivAt.fun_sum fun J _ ↦ ?_
    exact (((hasDerivAt_id s).const_add 1).pow (availVertices G L J).card).const_mul (lam ^ J.card)
  convert hsum using 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  set B := (availVertices G L J).card
  rcases Nat.eq_zero_or_pos B with h0 | hpos
  · simp [h0]
  · have hpow : (1 + s) ^ B = (1 + s) ^ (B - 1) * (1 + s) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
    rw [hpow]
    field_simp [h1s]

private lemma inhomogPartitionFun_ratio_le_rpow {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L R : Finset V} (hbip : G.IsBipartiteWith (L : Set V) (R : Set V))
    (hunion : (L : Set V) ∪ (R : Set V) = Set.univ)
    {tau lam : ℝ} (htau : 0 ≤ tau) (htau_le : tau ≤ lam) :
    inhomogPartitionFun G L R tau lam / inhomogPartitionFun G L R lam lam ≤
      ((1 + tau) / (1 + lam)) ^ (∑ v ∈ L, ((1 + lam) ^ G.degree v)⁻¹) := by
  classical
  have hlam : 0 ≤ lam := htau.trans htau_le
  set C := ∑ v ∈ L, ((1 + lam) ^ G.degree v)⁻¹
  set f : ℝ → ℝ := fun x ↦ Real.log (inhomogPartitionFun G L R x lam) - C * Real.log (1 + x)
  have hdf : ∀ s ∈ Set.Ici (0 : ℝ),
      ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt f d s := by
    intro s hs
    have hs0 : 0 ≤ s := hs
    have h1s : 0 < 1 + s := by linarith
    have hZs : 0 < inhomogPartitionFun G L R s lam :=
      inhomogPartitionFun_pos hbip hunion hs0 hlam
    have hdZ := (hasDerivAt_inhomogPartitionFun_left hbip hunion hs0).log hZs.ne'
    have hd1 : HasDerivAt (fun x ↦ C * Real.log (1 + x)) (C * (1 / (1 + s))) s := by
      have hlog := ((hasDerivAt_id s).const_add 1).log h1s.ne'
      exact hlog.const_mul C
    refine ⟨_, ?_, hdZ.sub hd1⟩
    rw [sub_nonneg]
    have hcard_sum : (∑ J ∈ R.powerset,
          ((availVertices G L J).card : ℝ) * lam ^ J.card *
            (1 + s) ^ (availVertices G L J).card) =
        ∑ v ∈ L, ∑ J ∈ R.powerset with Disjoint (G.neighborFinset v) J,
          lam ^ J.card * (1 + s) ^ (availVertices G L J).card := by
      have hcard_J : ∀ J : Finset V,
          ((availVertices G L J).card : ℝ) =
            ∑ v ∈ L, if Disjoint (G.neighborFinset v) J then (1 : ℝ) else 0 := by
        intro J
        have hfilt : availVertices G L J = L.filter (fun v ↦ Disjoint (G.neighborFinset v) J) := by
          ext v
          simp only [mem_availVertices, Finset.mem_filter]
          rw [← Finset.disjoint_coe, G.coe_neighborFinset v]
        rw [hfilt, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hd : Disjoint (G.neighborFinset v) J <;> simp [hd]
      simp_rw [hcard_J, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      by_cases hd : Disjoint (G.neighborFinset v) J <;> simp [hd]
    set Zs := inhomogPartitionFun G L R s lam
    set Nsum := ∑ J ∈ R.powerset,
      ((availVertices G L J).card : ℝ) * lam ^ J.card *
        (1 + s) ^ (availVertices G L J).card
    have hbound : Zs * C ≤ Nsum := by
      rw [hcard_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have h1pow : 0 < (1 + lam) ^ G.degree v := pow_pos (by linarith) _
      rw [← div_eq_mul_inv, div_le_iff₀ h1pow, mul_comm]
      exact inhomogPartitionFun_le_mul_disjoint_nhbd hbip hunion hv hs0 hlam
    have hdiv := div_le_div_of_nonneg_right hbound (mul_pos h1s hZs).le
    have h_lhs : C * (1 / (1 + s)) = Zs * C / ((1 + s) * Zs) := by
      field_simp [h1s.ne', hZs.ne']
    have h_rhs : Nsum / ((1 + s) * Zs) = (1 + s)⁻¹ * Nsum / Zs := by
      field_simp [h1s.ne', hZs.ne']
    rw [h_lhs, ← h_rhs]
    exact hdiv
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs ↦ (hdf s hs).choose_spec.2.continuousAt.continuousWithinAt)
      (fun s hs ↦
        (hdf s (interior_subset hs)).choose_spec.2.differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    obtain ⟨d, hd0, hd⟩ := hdf s (interior_subset hs)
    rwa [hd.deriv]
  have hfle : f tau ≤ f lam := hmono htau hlam htau_le
  have hZtau : 0 < inhomogPartitionFun G L R tau lam :=
    inhomogPartitionFun_pos hbip hunion htau hlam
  have hZlam : 0 < inhomogPartitionFun G L R lam lam :=
    inhomogPartitionFun_pos hbip hunion hlam hlam
  have h1tau : 0 < 1 + tau := by linarith
  have h1lam : 0 < 1 + lam := by linarith
  have hlog_le : Real.log (inhomogPartitionFun G L R tau lam / inhomogPartitionFun G L R lam lam) ≤
      Real.log ((1 + tau) / (1 + lam)) * C := by
    rw [Real.log_div hZtau.ne' hZlam.ne', Real.log_div h1tau.ne' h1lam.ne']
    dsimp [f] at hfle
    linarith
  rw [Real.rpow_def_of_pos (div_pos h1tau h1lam)]
  exact (Real.log_le_iff_le_exp (div_pos hZtau hZlam)).mp hlog_le

private lemma bipartite_charFun_norm_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L R : Finset V} (hbip : G.IsBipartiteWith (L : Set V) (R : Set V))
    (hunion : (L : Set V) ∪ (R : Set V) = Set.univ) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    ‖charFun (hardCoreSizeLaw G lam) t‖ ≤
      Real.exp (-min (lam / (1 + lam)) (2 * lam / (1 + lam) ^ 2) *
        Real.sin (t / 2) ^ 2 * ∑ v ∈ L, ((1 + lam) ^ G.degree v)⁻¹) := by
  classical
  have hdisj : Disjoint L R := Finset.disjoint_coe.mp hbip.disjoint
  set β := min (lam / (1 + lam)) (2 * lam / (1 + lam) ^ 2)
  set s2 := Real.sin (t / 2) ^ 2
  set h := 1 - β * s2
  set tau := (1 + lam) * h - 1
  have h1lam : 0 < 1 + lam := by linarith
  have hs2_0 : 0 ≤ s2 := sq_nonneg _
  have hs2_1 : s2 ≤ 1 := Real.sin_sq_le_one (t / 2)
  have hβ_pos : 0 < β := lt_min (div_pos hlam h1lam) (div_pos (by linarith) (sq_pos_of_pos h1lam))
  have hβ_le1 : β ≤ lam / (1 + lam) := min_le_left _ _
  have hβ_le2 : β ≤ 2 * lam / (1 + lam) ^ 2 := min_le_right _ _
  have hβ_mul : (1 + lam) * β ≤ lam := by
    have hmul := mul_le_mul_of_nonneg_left hβ_le1 h1lam.le
    rwa [mul_div_cancel₀ _ h1lam.ne'] at hmul
  have htau_nonneg : 0 ≤ tau := by
    have hle : (1 + lam) * β * s2 ≤ lam * 1 :=
      mul_le_mul hβ_mul hs2_1 hs2_0 hlam.le
    dsimp [tau, h]
    linarith
  have htau_le_lam : tau ≤ lam := by
    have hnonneg : 0 ≤ (1 + lam) * β * s2 :=
      mul_nonneg (mul_nonneg h1lam.le hβ_pos.le) hs2_0
    dsimp [tau, h]
    linarith
  have hh_eq : (1 + tau) / (1 + lam) = h := by
    dsimp [tau]
    field_simp [h1lam.ne']
    ring
  have hh_pos : 0 < h := by
    rw [← hh_eq]
    exact div_pos (by linarith) h1lam
  have h1tau_eq : 1 + tau = (1 + lam) * h := by dsimp [tau]; ring
  have hmod_le : ‖(1 : ℂ) + (lam : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ≤ 1 + tau := by
    rw [h1tau_eq]
    have hnonneg_r : 0 ≤ (1 + lam) * h := mul_nonneg h1lam.le hh_pos.le
    have hsq : ‖(1 : ℂ) + (lam : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ^ 2 ≤
        ((1 + lam) * h) ^ 2 := by
      rw [norm_one_add_mul_exp_I_sq]
      have h2β : 2 * (1 + lam) ^ 2 * β ≤ 4 * lam := by
        have hmul := mul_le_mul_of_nonneg_left hβ_le2 (sq_nonneg (1 + lam))
        rw [mul_div_cancel₀ _ (pow_ne_zero 2 h1lam.ne')] at hmul
        linarith
      have hprod : 2 * (1 + lam) ^ 2 * β * s2 ≤ 4 * lam * s2 :=
        mul_le_mul_of_nonneg_right h2β hs2_0
      have hsq_nonneg : 0 ≤ ((1 + lam) * β * s2) ^ 2 := sq_nonneg _
      dsimp [h]
      nlinarith
    exact abs_le_of_sq_le_sq' hsq hnonneg_r |>.2
  have hZ : 0 < partitionFun G lam := partitionFun_pos G hlam.le
  set w : ℂ := (lam : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  have hw_norm : ‖w‖ = lam := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcf_eq : charFun (hardCoreSizeLaw G lam) t =
      ((partitionFun G lam : ℝ) : ℂ)⁻¹ *
        ∑ J ∈ R.powerset, w ^ J.card * (1 + w) ^ (availVertices G L J).card := by
    rw [charFun_hardCoreSizeLaw G hlam.le t]
    have hterm_eq : ∑ I ∈ G.indepFinsets,
          ((lam ^ I.card / partitionFun G lam : ℝ) : ℂ) *
            Complex.exp ((I.card : ℝ) * t * Complex.I) =
        ((partitionFun G lam : ℝ) : ℂ)⁻¹ *
          ∑ I ∈ G.indepFinsets, w ^ (I ∩ R).card * w ^ (I ∩ L).card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      have hcard := isBipartiteWith_card_inter_add hdisj hunion I
      have hexp : Complex.exp ((I.card : ℝ) * t * Complex.I) =
          (Complex.exp ((t : ℂ) * Complex.I)) ^ I.card := by
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [hexp, ← hcard]
      dsimp [w]
      push_cast
      rw [mul_pow, mul_pow, pow_add, pow_add]
      ring
    rw [hterm_eq, sum_indepFinsets_eq_sum_bipartition hbip hunion
      (fun J K ↦ w ^ J.card * w ^ K.card)]
    congr 1
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [← Finset.mul_sum, sum_powerset_pow_card]
  have hcf_le_ratio : ‖charFun (hardCoreSizeLaw G lam) t‖ ≤
      inhomogPartitionFun G L R tau lam / inhomogPartitionFun G L R lam lam := by
    rw [hcf_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hZ.le,
      inv_mul_eq_div, inhomogPartitionFun_self G hdisj hunion lam,
      inhomogPartitionFun_eq_sum_powerset G (isBipartiteWith_indep_left hbip)
        (isBipartiteWith_indep_left hbip.symm) hdisj hunion tau lam]
    refine div_le_div_of_nonneg_right ?_ hZ.le
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ ↦ ?_)
    rw [norm_mul, norm_pow, norm_pow, hw_norm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hmod_le _)
      (pow_nonneg hlam.le _)
  set C := ∑ v ∈ L, ((1 + lam) ^ G.degree v)⁻¹
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (pow_nonneg h1lam.le _)
  have hrpow := inhomogPartitionFun_ratio_le_rpow hbip hunion htau_nonneg htau_le_lam
  rw [hh_eq] at hrpow
  have hh_exp : h ^ C ≤ Real.exp (-β * s2 * C) := by
    rw [Real.rpow_def_of_pos hh_pos]
    apply Real.exp_le_exp.mpr
    have hlog_h : Real.log h ≤ -β * s2 := by
      refine (Real.log_le_iff_le_exp hh_pos).mpr ?_
      have he := Real.add_one_le_exp (-β * s2)
      dsimp [h]
      linarith
    exact mul_le_mul_of_nonneg_right hlog_h hC_nonneg
  exact (hcf_le_ratio.trans hrpow).trans hh_exp

/-- Uniform sub-Gaussian-type decay $|\mathbb{E}_\lambda e^{i t X}| \le \exp(-c n \sin^2(t / 2))$
for the size characteristic function of finite forests over `fugacityInterval`. -/
theorem exists_forest_charFun_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type*} [Fintype V] (F : SimpleGraph V),
      F.IsAcyclic → ∀ lam ∈ fugacityInterval, ∀ t : ℝ,
        ‖charFun (hardCoreSizeLaw F lam) t‖ ≤
          Real.exp (-c * (Fintype.card V : ℝ) * Real.sin (t / 2) ^ 2) := by
  refine ⟨12 / 28561, by norm_num, fun {V} _ F hF lam hlam t ↦ ?_⟩
  classical
  obtain ⟨hlow, hhigh⟩ := mem_fugacityInterval.mp hlam
  have hpos : 0 < lam := by linarith
  have h1lam : 0 < 1 + lam := by linarith
  obtain ⟨L, R, hbip, hunion, hLcard⟩ := exists_finset_isBipartiteWith_half_le hF.isBipartite
  have hdeg : ∑ v ∈ L, F.degree v ≤ 2 * L.card := by
    calc
      ∑ v ∈ L, F.degree v = F.edgeFinset.card :=
        F.isBipartiteWith_sum_degrees_eq_card_edges hbip
      _ ≤ Fintype.card V := acyclic_card_edgeFinset_le_card hF
      _ ≤ 2 * L.card := hLcard
  have hjensen := sum_inv_one_add_pow_degree_ge F L hdeg hpos.le
  have hC_ge : (Fintype.card V : ℝ) / 338 ≤ ∑ v ∈ L, ((1 + lam) ^ F.degree v)⁻¹ := by
    have hcard_cast : (Fintype.card V : ℝ) ≤ 2 * (L.card : ℝ) := by exact_mod_cast hLcard
    have hsq : (1 + lam) ^ 2 ≤ (13 : ℝ) ^ 2 := pow_le_pow_left₀ h1lam.le (by linarith) 2
    have h1 : (Fintype.card V : ℝ) / 338 ≤ (L.card : ℝ) / (1 + lam) ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos h1lam)]
      nlinarith
    exact h1.trans hjensen
  have hβ_ge : (24 / 169 : ℝ) ≤ min (lam / (1 + lam)) (2 * lam / (1 + lam) ^ 2) := by
    refine le_min ?_ ?_
    · rw [div_le_div_iff₀ (by norm_num) h1lam]
      linarith
    · rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos h1lam)]
      have hquad : 0 ≤ 2 * (12 - lam) * (12 * lam - 1) := by nlinarith
      nlinarith
  refine (bipartite_charFun_norm_le hbip hunion hpos t).trans (Real.exp_le_exp.mpr ?_)
  have hs2 : 0 ≤ Real.sin (t / 2) ^ 2 := sq_nonneg _
  have hprod1 : (24 / 169 : ℝ) * Real.sin (t / 2) ^ 2 ≤
      min (lam / (1 + lam)) (2 * lam / (1 + lam) ^ 2) * Real.sin (t / 2) ^ 2 :=
    mul_le_mul_of_nonneg_right hβ_ge hs2
  have hprod2 : ((24 / 169 : ℝ) * Real.sin (t / 2) ^ 2) * ((Fintype.card V : ℝ) / 338) ≤
      (min (lam / (1 + lam)) (2 * lam / (1 + lam) ^ 2) * Real.sin (t / 2) ^ 2) *
        ∑ v ∈ L, ((1 + lam) ^ F.degree v)⁻¹ :=
    mul_le_mul hprod1 hC_ge (div_nonneg (Nat.cast_nonneg _) (by norm_num))
      (mul_nonneg (le_trans (by norm_num) hβ_ge) hs2)
  linarith

end Papers.arxiv_2609_20961
