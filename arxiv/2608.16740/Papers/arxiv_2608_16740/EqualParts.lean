module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunqiu Fang, Rongxing Xu, "Codegree
   Thresholds for $\lambda$-Choosability of Graphs", arXiv:2608.16740 (v1),
   https://arxiv.org/abs/2608.16740. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16740.ArrayInequalities
public import Papers.arxiv_2608_16740.Defs
public import Papers.arxiv_2608_16740.RejectionSets
public import Papers.arxiv_2608_16740.WeightedContainers
public import Papers.arxiv_2608_16740.WeightedGraphs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Equal-Part Codegree Threshold Upper Bound via Random List Assignments

This module completes under standard Lean axioms the proof of the asymptotic upper bound
$f(\{k \star q\}) \le \rho_q^{-(1 + o(1)) k}$ on the minimum $q$-codegree threshold for equal-part
$\lambda$-choosability:

- **Online prefix invariance**: prefix determination of $\mathbf{C} \cap V_h$,
  $R(\mathbf{C}) \cap V_h$, and the survival event $\mathcal{A}(\mathbf{T}, h)$ from
  $\mathbf{T} \cap V_h$ (`restrictTuple_containerTuple_eq`,
  `rejectionSet_containerTuple_inter_initialSegment`, `SurvivesOnPrefix`,
  `survivesOnPrefix_restrictTuple_iff`).
- **Finite uniform $\{\ell \star q\}$-list configuration bounds**: normalized counting on
  `ListConfig V q t ℓ`, pool/vertex rejection bounds (`poolRejectProb_ge_max_sub_pow`,
  `vertexRejectProb_ge_pow`), and survival bound $\mathbb{P}(\mathcal{A}(\mathbf{T}, h)) \le
  \exp(-\beta h p / 2)$ (`uniformProb_survivesOnPrefix_le`).
- **Container threshold choice and asymptotic union bound**: explicit $\zeta(q, \varepsilon)$
  (`zetaChoice`, `zetaChoice_spec`), rejection-power bound (`reject_power_ge_rpow`), exponent
  comparison (`eventually_count_exponent_comparison`), geometric tail
  (`eventually_geom_tail_lt_one`), ceiling bound (`codegreeThreshold_equalParts_le_ceil_exp`), and
  asymptotic threshold bound (`exists_codegreeThreshold_equalParts_le_rho_rpow`,
  `thm_equal_upper_enat`).

## Source correspondence

- `20260818.tex`: Theorem `\label{thm:equal-upper}` (lines 236–239),
  Section 4.3 (lines 1550–1593), and Section 4.3.2 (lines 1804–2011).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_16740

open Filter Finset Function Real Topology

/-! ### Prefix determination of restricted containers, rejection sets, and survival events -/

/-- Online prefix invariance for container tuples:
$\mathbf{C}(\mathbf{T}) \cap V_h = \mathbf{C}(\mathbf{T} \cap V_h) \cap V_h$. -/
theorem restrictTuple_containerTuple_eq {V : Type*} [Fintype V] {n q t : ℕ}
    (G : SimpleGraph V) (v : Fin n ≃ V) (ζ : ℝ) (T : Fin q → Fin t → Finset V) (h : ℕ) :
    restrictTuple (containerTuple G v ζ T) (initialSegment v h) =
      restrictTuple (containerTuple G v ζ (restrictTuple T (initialSegment v h)))
        (initialSegment v h) := by
  classical
  ext i j x
  simp only [restrictTuple_apply, containerTuple_apply]
  exact (congrArg (x ∈ ·)
    (buildContainer_inter_initialSegment (cliqueAuxGraph G q)
      (cliqueEdgeWeight G q) v ζ (T i j) h)).to_iff

/-- For any vertex `u ∈ initialSegment v h`, membership in `containerTuple G v ζ T i j` depends
only on `restrictTuple T (initialSegment v h)`. -/
theorem mem_containerTuple_restrictTuple_iff {V : Type*} [Fintype V] {n q t : ℕ}
    (G : SimpleGraph V) (v : Fin n ≃ V) (ζ : ℝ) (T : Fin q → Fin t → Finset V)
    {h : ℕ} {u : V} (hu : u ∈ initialSegment v h) (i : Fin q) (j : Fin t) :
    u ∈ containerTuple G v ζ (restrictTuple T (initialSegment v h)) i j ↔
      u ∈ containerTuple G v ζ T i j := by
  classical
  have h1 : u ∈ restrictTuple (containerTuple G v ζ T) (initialSegment v h) i j ↔
      u ∈ restrictTuple (containerTuple G v ζ (restrictTuple T (initialSegment v h)))
        (initialSegment v h) i j := by rw [restrictTuple_containerTuple_eq]
  simp only [restrictTuple_apply, Finset.mem_inter, hu, and_true] at h1
  exact h1.symm

/-- On `initialSegment v h`, `avoidDensity` is invariant under restricting `T` to
`initialSegment v h`. -/
theorem avoidDensity_containerTuple_restrictTuple {V : Type*} [Fintype V] {n q t : ℕ}
    (G : SimpleGraph V) (v : Fin n ≃ V) (ζ : ℝ) (T : Fin q → Fin t → Finset V)
    {h : ℕ} {u : V} (hu : u ∈ initialSegment v h) (i : Fin q) :
    avoidDensity (containerTuple G v ζ (restrictTuple T (initialSegment v h))) i u =
      avoidDensity (containerTuple G v ζ T) i u := by
  classical
  rw [avoidDensity_def, avoidDensity_def, containerDensity_def, containerDensity_def]
  congr 4
  ext j
  rw [Finset.mem_filter, Finset.mem_filter, mem_containerTuple_restrictTuple_iff G v ζ T hu i j]

/-- Prefix determination of $R(\mathbf{C}) \cap V_h$: restricting `T` to `initialSegment v h`
leaves `rejectionSet (containerTuple G v ζ T) γ ∩ initialSegment v h` unchanged. -/
theorem rejectionSet_containerTuple_inter_initialSegment {V : Type*} [Fintype V] {n q t : ℕ}
    (G : SimpleGraph V) (v : Fin n ≃ V) (ζ γ : ℝ) (T : Fin q → Fin t → Finset V) (h : ℕ) :
    (by
      classical
      exact rejectionSet (containerTuple G v ζ T) γ ∩ initialSegment v h =
        rejectionSet (containerTuple G v ζ (restrictTuple T (initialSegment v h))) γ ∩
          initialSegment v h) := by
  classical
  ext u
  simp only [Finset.mem_inter, mem_rejectionSet]
  exact and_congr_left fun hu ↦ by
    rw [Finset.prod_congr rfl fun i _ ↦ avoidDensity_containerTuple_restrictTuple G v ζ T hu i]

/-- On `initialSegment v h`, rejection of `restrictTuple C (initialSegment v h)` at `u` is
equivalent to rejection of `C` at `u`. -/
theorem isRejectedAt_restrictTuple_iff {V : Type*} {n q t : ℕ} {v : Fin n ≃ V}
    {C : Fin q → Fin t → Finset V} {L : V → Finset (Fin q × Fin t)} {h : ℕ} {u : V}
    (hu : u ∈ initialSegment v h) :
    IsRejectedAt (restrictTuple C (initialSegment v h)) L u ↔ IsRejectedAt C L u := by
  classical
  simp [isRejectedAt_iff, restrictTuple_apply, hu]

/-- Survival event $\mathcal{A}(\mathbf{T}, h)$: the container tuple determined by `T` is not
rejected at any vertex of $R(\mathbf{C}) \cap V_h$ under list assignment `L`. -/
def SurvivesOnPrefix {V : Type*} [Fintype V] {n q t : ℕ} (G : SimpleGraph V)
    (v : Fin n ≃ V) (ζ γ : ℝ) (T : Fin q → Fin t → Finset V) (h : ℕ)
    (L : V → Finset (Fin q × Fin t)) : Prop :=
  ∀ u : V, u ∈ rejectionSet (containerTuple G v ζ T) γ → u ∈ initialSegment v h →
    ¬ IsRejectedAt (containerTuple G v ζ T) L u

theorem survivesOnPrefix_def {V : Type*} [Fintype V] {n q t : ℕ} (G : SimpleGraph V)
    (v : Fin n ≃ V) (ζ γ : ℝ) (T : Fin q → Fin t → Finset V) (h : ℕ)
    (L : V → Finset (Fin q × Fin t)) :
    SurvivesOnPrefix G v ζ γ T h L =
      (∀ u : V, u ∈ rejectionSet (containerTuple G v ζ T) γ → u ∈ initialSegment v h →
        ¬ IsRejectedAt (containerTuple G v ζ T) L u) := by
  unfold SurvivesOnPrefix; rfl

@[simp, grind =]
theorem survivesOnPrefix_iff {V : Type*} [Fintype V] {n q t : ℕ} {G : SimpleGraph V}
    {v : Fin n ≃ V} {ζ γ : ℝ} {T : Fin q → Fin t → Finset V} {h : ℕ}
    {L : V → Finset (Fin q × Fin t)} :
    SurvivesOnPrefix G v ζ γ T h L ↔
      ∀ u : V, u ∈ rejectionSet (containerTuple G v ζ T) γ → u ∈ initialSegment v h →
        ¬ IsRejectedAt (containerTuple G v ζ T) L u := by
  unfold SurvivesOnPrefix; rfl

/-- Prefix determination of the survival event $\mathcal{A}(\mathbf{T}, h)$:
`SurvivesOnPrefix` depends on `T` only through `restrictTuple T (initialSegment v h)`. -/
theorem survivesOnPrefix_restrictTuple_iff {V : Type*} [Fintype V] {n q t : ℕ}
    (G : SimpleGraph V) (v : Fin n ≃ V) (ζ γ : ℝ) (T : Fin q → Fin t → Finset V) (h : ℕ)
    (L : V → Finset (Fin q × Fin t)) :
    SurvivesOnPrefix G v ζ γ (restrictTuple T (initialSegment v h)) h L ↔
      SurvivesOnPrefix G v ζ γ T h L := by
  classical
  have hinter := rejectionSet_containerTuple_inter_initialSegment G v ζ γ T h
  rw [survivesOnPrefix_iff, survivesOnPrefix_iff]
  refine forall_congr' fun u ↦ ?_
  by_cases hu_seg : u ∈ initialSegment v h
  · have hmem : u ∈ rejectionSet (containerTuple G v ζ (restrictTuple T (initialSegment v h))) γ ↔
        u ∈ rejectionSet (containerTuple G v ζ T) γ := by
      have hiff := Finset.ext_iff.mp hinter u
      simp only [Finset.mem_inter, hu_seg, and_true] at hiff
      exact hiff.symm
    have hrej : IsRejectedAt (containerTuple G v ζ (restrictTuple T (initialSegment v h))) L u ↔
        IsRejectedAt (containerTuple G v ζ T) L u := by
      simp only [isRejectedAt_iff]
      exact forall₂_congr fun p _ ↦
        not_congr (mem_containerTuple_restrictTuple_iff G v ζ T hu_seg p.1 p.2)
    rw [hmem, hrej]
  · constructor <;> intro _ _ hu <;> exact absurd hu hu_seg

/-! ### Finite uniform $\{\ell \star q\}$-list configuration space and rejection probabilities -/

/-- Type of $\ell$-element color subsets chosen from a single equal-size pool `Fin t`. -/
abbrev EqualPoolList (t ℓ : ℕ) : Type :=
  {S : Finset (Fin t) // S.card = ℓ}

/-- Finite configuration space of vertex-by-pool $\ell$-subsets producing $\{\ell \star q\}$-list
assignments on pools `X_i = {i} × Fin t`. -/
abbrev ListConfig (V : Type*) (q t ℓ : ℕ) : Type _ :=
  V → Fin q → EqualPoolList t ℓ

/-- List assignment $L_\omega(u) = \bigcup_{i = 1}^q (\{i\} \times \omega(u, i))$ associated with
a configuration `ω : ListConfig V q t ℓ`. -/
def configListAssignment {V : Type*} {q t ℓ : ℕ} (ω : ListConfig V q t ℓ) :
    V → Finset (Fin q × Fin t) :=
  fun u ↦ Finset.univ.biUnion (fun i : Fin q ↦
    ((ω u i).val).map ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩)

theorem configListAssignment_def {V : Type*} {q t ℓ : ℕ} (ω : ListConfig V q t ℓ) :
    configListAssignment ω =
      fun u ↦ Finset.univ.biUnion (fun i : Fin q ↦
        ((ω u i).val).map ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
  unfold configListAssignment; rfl

@[simp, grind =]
theorem mem_configListAssignment {V : Type*} {q t ℓ : ℕ} {ω : ListConfig V q t ℓ} {u : V}
    {p : Fin q × Fin t} :
    p ∈ configListAssignment ω u ↔ p.2 ∈ (ω u p.1).val := by
  rw [configListAssignment_def]
  rcases p with ⟨i, j⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map]
  exact ⟨fun ⟨_, _, hj', heq⟩ ↦ (Prod.mk.inj heq).1 ▸ (Prod.mk.inj heq).2 ▸ hj',
    fun hj ↦ ⟨i, j, hj, rfl⟩⟩

/-- Every configuration `ω : ListConfig V q t ℓ` induces a valid $\{\ell \star q\}$-list
assignment when $\ell, q \ge 1$. -/
theorem isLambdaAssignment_configListAssignment {V : Type*} {q t ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hq : 1 ≤ q) (ω : ListConfig V q t ℓ) :
    IsLambdaAssignment (configListAssignment ω) (equalParts ℓ q hℓ hq) := by
  let emb : Fin q → Fin t ↪ Fin q × Fin t :=
    fun i ↦ ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  refine IsLambdaAssignment.of_disjoint_finset_pools (k := fun _ : Fin q ↦ ℓ)
    (X := fun i ↦ (Finset.univ : Finset (Fin t)).map (emb i))
    (L_part := fun u i ↦ ((ω u i).val).map (emb i)) ?_ ?_ ?_ ?_ ?_
  · simp [List.ofFn_const, Multiset.coe_replicate]
  · intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    rintro p hp1 hp2
    obtain ⟨_, -, rfl⟩ := Finset.mem_map.mp hp1
    obtain ⟨_, -, heq⟩ := Finset.mem_map.mp hp2
    exact hne (Prod.mk.inj heq).1.symm
  · exact fun _ _ ↦ Finset.map_subset_map.mpr (Finset.subset_univ _)
  · intro u i; rw [Finset.card_map, (ω u i).property]
  · intro u; rw [configListAssignment_def]

/-- Uniform probability (normalized counting measure) of a predicate `P` on a finite type `Ω`. -/
noncomputable def uniformProb {Ω : Type*} [Finite Ω] (P : Ω → Prop) : ℝ :=
  let ft : Fintype Ω := Fintype.ofFinite Ω
  ((@Finset.filter Ω P (Classical.decPred P) (@Finset.univ Ω ft)).card : ℝ) /
    (@Fintype.card Ω ft : ℝ)

theorem uniformProb_def {Ω : Type*} [Finite Ω] (P : Ω → Prop) :
    uniformProb P =
      let ft : Fintype Ω := Fintype.ofFinite Ω
      ((@Finset.filter Ω P (Classical.decPred P) (@Finset.univ Ω ft)).card : ℝ) /
        (@Fintype.card Ω ft : ℝ) := by
  unfold uniformProb; rfl

private theorem uniformProb_eq_card_filter_div {Ω : Type*} [Fintype Ω] (P : Ω → Prop)
    [DecidablePred P] :
    uniformProb P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by
  rw [uniformProb_def]
  dsimp only
  rw [Subsingleton.elim (Fintype.ofFinite Ω) ‹Fintype Ω›,
    Subsingleton.elim (Classical.decPred P) ‹DecidablePred P›]

private theorem uniformProb_pi_forall {ι α : Type*} [Fintype ι] [Finite α] (P : ι → α → Prop) :
    uniformProb (fun f : ι → α ↦ ∀ i : ι, P i (f i)) = ∏ i : ι, uniformProb (P i) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let g : ι → α → ℝ := fun i a ↦ if P i a then 1 else 0
  have hprod_ind : ∀ f : ι → α, (∏ i : ι, g i (f i)) = if ∀ i : ι, P i (f i) then 1 else 0 := by
    intro f; split_ifs with hgood
    · exact Finset.prod_eq_one fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hgood i) h
    · rcases not_forall.mp hgood with ⟨i₀, hi₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hi₀)
  have hcard_eq : ((Finset.univ.filter (fun f : ι → α ↦ ∀ i : ι, P i (f i))).card : ℝ) =
      ∏ i : ι, ((Finset.univ.filter (P i)).card : ℝ) := by
    have hsum : ((Finset.univ.filter (fun f : ι → α ↦ ∀ i : ι, P i (f i))).card : ℝ) =
        ∑ f : ι → α, ∏ i : ι, g i (f i) := by simp_rw [hprod_ind, Finset.sum_boole]
    have hpi : (Fintype.piFinset fun _ : ι ↦ (Finset.univ : Finset α)) = Finset.univ :=
      Fintype.piFinset_univ
    have hfact : (∑ f : ι → α, ∏ i : ι, g i (f i)) = ∏ i : ι, ∑ a : α, g i a := by
      simpa [hpi] using (Finset.prod_univ_sum (fun _ : ι ↦ (Finset.univ : Finset α)) g).symm
    rw [hsum, hfact]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [g, Finset.sum_boole]
  have hcard_fn : (Fintype.card (ι → α) : ℝ) = ∏ _i : ι, (Fintype.card α : ℝ) := by
    simp [Fintype.card_pi]
  rw [uniformProb_eq_card_filter_div, hcard_eq, hcard_fn, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (uniformProb_eq_card_filter_div (P i)).symm

private theorem uniformProb_not {Ω : Type*} [Finite Ω] [Nonempty Ω] (P : Ω → Prop) :
    uniformProb (fun ω ↦ ¬ P ω) = 1 - uniformProb P := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpart : ((Finset.univ.filter P).card : ℝ) +
      ((Finset.univ.filter (fun ω ↦ ¬ P ω)).card : ℝ) = (Fintype.card Ω : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  rw [uniformProb_eq_card_filter_div, uniformProb_eq_card_filter_div, eq_sub_iff_add_eq, ← add_div,
    div_eq_one_iff_eq hpos.ne']
  linarith

private theorem card_equalPoolList (t ℓ : ℕ) :
    Fintype.card (EqualPoolList t ℓ) = Nat.choose t ℓ := by
  let e : EqualPoolList t ℓ ≃ ↥((Finset.univ : Finset (Fin t)).powersetCard ℓ) :=
    ⟨fun S ↦ ⟨S.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.property⟩⟩,
      fun S ↦ ⟨S.val, (Finset.mem_powersetCard.mp S.property).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

private theorem card_equalPoolList_subset {t ℓ : ℕ} (A : Finset (Fin t)) :
    (Finset.univ.filter (fun S : EqualPoolList t ℓ ↦ S.val ⊆ A)).card = Nat.choose A.card ℓ := by
  rw [← Finset.card_powersetCard ℓ A]
  refine Finset.card_bij (fun S _ ↦ S.val)
    (fun S hS ↦ Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hS).2, S.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun T hT ↦ ⟨⟨T, (Finset.mem_powersetCard.mp hT).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp hT).1⟩, rfl⟩)

/-- Single-pool rejection probability lower bound: for `1 ≤ t` and `ℓ ≤ t`, choosing an $\ell$-set
uniformly from `Fin t` avoids `u` in pool `i` with probability at least
$\max(b_i(u) - (\ell - 1) / t, 0)^\ell$. -/
theorem poolRejectProb_ge_max_sub_pow {V : Type*} {q t ℓ : ℕ} (ht : 1 ≤ t) (hℓ : ℓ ≤ t)
    (C : Fin q → Fin t → Finset V) (i : Fin q) (u : V) :
    max (avoidDensity C i u - ((ℓ : ℝ) - 1) / (t : ℝ)) 0 ^ ℓ ≤
      uniformProb (fun S : EqualPoolList t ℓ ↦ ∀ j ∈ S.val, u ∉ C i j) := by
  classical
  let A : Finset (Fin t) := Finset.univ.filter (fun j : Fin t ↦ u ∉ C i j)
  have hA_le : A.card ≤ t := by simpa using Finset.card_le_univ A
  have hcard_filt :
      (Finset.univ.filter (fun S : EqualPoolList t ℓ ↦ ∀ j ∈ S.val, u ∉ C i j)).card =
        Nat.choose A.card ℓ := by
    rw [← card_equalPoolList_subset A]; congr 1; ext S; simp [A, Finset.subset_iff]
  rw [uniformProb_eq_card_filter_div, hcard_filt, card_equalPoolList,
    avoidDensity_eq_card_div ht C i u]
  exact binomial_ratio_ge_max_sub_pow hA_le hℓ ht

/-- Single-vertex rejection probability lower bound across all `q` pools: for
`u ∈ rejectionSet C γ` with `0 ≤ rho q - γ - q * δ`, a uniform single-vertex choice rejects `C` at
`u` with probability at least $(\rho_q - \gamma - q \delta)^\ell$. -/
theorem vertexRejectProb_ge_pow {V : Type*} [Fintype V] {q t ℓ : ℕ} (ht : 1 ≤ t)
    (hℓ : ℓ ≤ t) (C : Fin q → Fin t → Finset V) {γ : ℝ} {u : V} (hu : u ∈ rejectionSet C γ)
    (hnonneg : 0 ≤ rho q - γ - (q : ℝ) * (((ℓ : ℝ) - 1) / (t : ℝ))) :
    (rho q - γ - (q : ℝ) * (((ℓ : ℝ) - 1) / (t : ℝ))) ^ ℓ ≤
      uniformProb
        (fun f : Fin q → EqualPoolList t ℓ ↦ ∀ i : Fin q, ∀ j ∈ (f i).val, u ∉ C i j) := by
  let δ : ℝ := ((ℓ : ℝ) - 1) / (t : ℝ)
  let P_pool : Fin q → EqualPoolList t ℓ → Prop := fun i S ↦ ∀ j ∈ S.val, u ∉ C i j
  rw [uniformProb_pi_forall P_pool]
  have hprod_ge :
      (∏ i : Fin q, max (avoidDensity C i u - δ) 0) ^ ℓ ≤ ∏ i : Fin q, uniformProb (P_pool i) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (le_max_right _ _) ℓ)
      fun i _ ↦ poolRejectProb_ge_max_sub_pow ht hℓ C i u
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · simpa using hprod_ge
  · have hδ_nonneg : 0 ≤ δ := by
      have hℓ_real : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_pos
      exact div_nonneg (by linarith) (Nat.cast_nonneg t)
    have hbern := prod_max_sub_ge_prod_sub_sum (Finset.univ : Finset (Fin q))
      (x := fun i : Fin q ↦ avoidDensity C i u) (y := fun _ : Fin q ↦ δ)
      (fun i _ ↦ avoidDensity_nonneg C i u) (fun i _ ↦ avoidDensity_le_one C i u)
      (fun _ _ ↦ hδ_nonneg)
    have hsum_δ : (∑ _i : Fin q, δ) = (q : ℝ) * δ := by simp
    have hu_rej : rho q - γ ≤ ∏ i : Fin q, avoidDensity C i u := mem_rejectionSet.mp hu
    exact (pow_le_pow_left₀ hnonneg (by linarith) ℓ).trans hprod_ge

/-- Exponential upper bound on the survival probability of `SurvivesOnPrefix`: if
$0 \le \rho_q - \gamma - q \delta$ and $|R(\mathbf{C}) \cap V_h| \ge \beta h / 2$, then
$\mathbb{P}(\mathcal{A}(\mathbf{T}, h)) \le
\exp(-\beta h (\rho_q - \gamma - q \delta)^\ell / 2)$. -/
theorem uniformProb_survivesOnPrefix_le {V : Type*} [Fintype V] {n q t ℓ h : ℕ}
    {G : SimpleGraph V} (ht : 1 ≤ t) (hℓ : ℓ ≤ t) (v : Fin n ≃ V) {ζ γ β : ℝ}
    (hnonneg : 0 ≤ rho q - γ - (q : ℝ) * (((ℓ : ℝ) - 1) / (t : ℝ)))
    (T : Fin q → Fin t → Finset V)
    (hR_card :
      β * (h : ℝ) / 2 ≤
        (((by classical exact
            (rejectionSet (containerTuple G v ζ T) γ ∩ initialSegment v h).card : ℕ) : ℝ))) :
    let p_rej := (rho q - γ - (q : ℝ) * (((ℓ : ℝ) - 1) / (t : ℝ))) ^ ℓ
    uniformProb
        (fun ω : ListConfig V q t ℓ ↦ SurvivesOnPrefix G v ζ γ T h (configListAssignment ω)) ≤
      Real.exp (-(β * (h : ℝ) * p_rej / 2)) := by
  intro p_rej
  classical
  let C := containerTuple G v ζ T
  let U := rejectionSet C γ ∩ initialSegment v h
  let Single := Fin q → EqualPoolList t ℓ
  have hSingle_pos : 0 < Fintype.card Single := by
    rw [Fintype.card_fun, Fintype.card_fin, card_equalPoolList]
    exact pow_pos (Nat.choose_pos hℓ) q
  let instNonemptySingle : Nonempty Single := Fintype.card_pos_iff.mp hSingle_pos
  have hSingle_card_pos : (0 : ℝ) < (Fintype.card Single : ℝ) := Nat.cast_pos.mpr hSingle_pos
  let rejSingle : V → Single → Prop := fun u f ↦ ∀ i : Fin q, ∀ j ∈ (f i).val, u ∉ C i j
  let P_u : V → Single → Prop := fun u f ↦ u ∈ U → ¬ rejSingle u f
  have hsurv_eq : (fun ω : ListConfig V q t ℓ ↦
      SurvivesOnPrefix G v ζ γ T h (configListAssignment ω)) =
      fun ω : V → Single ↦ ∀ u : V, P_u u (ω u) := by
    ext ω; rw [survivesOnPrefix_iff]; refine forall_congr' fun u ↦ ?_
    have hrej_iff : IsRejectedAt C (configListAssignment ω) u ↔ rejSingle u (ω u) := by
      simp only [isRejectedAt_iff, Prod.forall, mem_configListAssignment, rejSingle]
    change (u ∈ rejectionSet C γ → u ∈ initialSegment v h →
      ¬ IsRejectedAt C (configListAssignment ω) u) ↔ P_u u (ω u)
    simp only [P_u, U, Finset.mem_inter, and_imp, hrej_iff]
  rw [hsurv_eq, uniformProb_pi_forall P_u]
  have hterm :
      ∀ u : V, uniformProb (P_u u) = if u ∈ U then 1 - uniformProb (rejSingle u) else 1 := by
    intro u
    by_cases huU : u ∈ U
    · have hp_eq : P_u u = fun f ↦ ¬ rejSingle u f := by ext f; simp [P_u, huU]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd huU h, hp_eq,
        @uniformProb_not Single _ instNonemptySingle]
    · have hp_eq : P_u u = fun _ ↦ True := by ext f; simp [P_u, huU]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h huU, hp_eq, uniformProb_eq_card_filter_div]
      simp
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hfilt_U : Finset.univ.filter (· ∈ U) = U := by ext u; simp
  rw [hfilt_U]
  have hp_rej_nn : 0 ≤ p_rej := pow_nonneg hnonneg ℓ
  have hfactor_le : ∀ u ∈ U,
      0 ≤ 1 - uniformProb (rejSingle u) ∧ 1 - uniformProb (rejSingle u) ≤ Real.exp (-p_rej) := by
    intro u huU
    have hp_u : p_rej ≤ uniformProb (rejSingle u) :=
      vertexRejectProb_ge_pow ht hℓ C (Finset.mem_inter.mp huU).1 hnonneg
    have hprob_le_one : uniformProb (rejSingle u) ≤ 1 := by
      rw [uniformProb_eq_card_filter_div, div_le_one hSingle_card_pos]
      exact_mod_cast Finset.card_le_univ (Finset.univ.filter (rejSingle u))
    exact ⟨by linarith, by linarith [Real.add_one_le_exp (-p_rej)]⟩
  calc
    (∏ u ∈ U, (1 - uniformProb (rejSingle u)))
      ≤ ∏ _u ∈ U, Real.exp (-p_rej) :=
        Finset.prod_le_prod₀ (fun u hu ↦ (hfactor_le u hu).1) (fun u hu ↦ (hfactor_le u hu).2)
    _ = Real.exp (-(U.card : ℝ) * p_rej) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-(β * (h : ℝ) * p_rej / 2)) :=
        Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hR_card hp_rej_nn])

/-! ### Explicit container threshold choice $\zeta(q, \varepsilon)$ and asymptotic bounds -/

/-- Explicit choice of the container parameter $\zeta(q, \varepsilon) \in (0, 1)$ ensuring
$\rho_q - 2 \gamma > 0$ and Inequality `\eqref{eq:zeta-choice}`. -/
noncomputable def zetaChoice (q : ℕ) (ε : ℝ) : ℝ :=
  let η := ε / (4 * (1 - ε)) * Real.log (1 / rho q)
  let γ₀ := min (1 / 2 : ℝ) (rho q * (1 - Real.exp (-η)) / 4)
  γ₀ ^ 2 / (2 * (q : ℝ) * (Nat.choose (q + 1) 2 : ℝ))

theorem zetaChoice_def (q : ℕ) (ε : ℝ) :
    zetaChoice q ε =
      let η := ε / (4 * (1 - ε)) * Real.log (1 / rho q)
      let γ₀ := min (1 / 2 : ℝ) (rho q * (1 - Real.exp (-η)) / 4)
      γ₀ ^ 2 / (2 * (q : ℝ) * (Nat.choose (q + 1) 2 : ℝ)) := by
  unfold zetaChoice; rfl

/-- Properties of `zetaChoice q ε` (`\eqref{eq:zeta-choice}`) for $q \ge 1$ and
$0 < \varepsilon < 1 / 2$. -/
theorem zetaChoice_spec {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    let ζ := zetaChoice q ε
    let γ := Real.sqrt (2 * (q : ℝ) * (Nat.choose (q + 1) 2 : ℝ) * ζ)
    0 < ζ ∧ ζ < 1 ∧ 0 < γ ∧ γ < 1 ∧ 0 < rho q - 2 * γ ∧
    (1 - ε) * Real.log (1 / (rho q - 2 * γ)) / Real.log (1 / rho q) < 1 - ε / 2 := by
  intro ζ γ
  have hrho_pos : 0 < rho q := rho_pos hq
  have hlog_pos : 0 < Real.log (1 / rho q) := log_one_div_rho_pos hq
  have h1ε_pos : 0 < 1 - ε := by linarith
  set η : ℝ := ε / (4 * (1 - ε)) * Real.log (1 / rho q)
  have hη_pos : 0 < η := by positivity
  have hexp_lt_one : Real.exp (-η) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1_sub_exp_pos : 0 < 1 - Real.exp (-η) := by linarith
  set γ₀ : ℝ := min (1 / 2 : ℝ) (rho q * (1 - Real.exp (-η)) / 4)
  have hγ₀_pos : 0 < γ₀ := lt_min (by norm_num) (by positivity)
  have hγ₀_le_half : γ₀ ≤ 1 / 2 := min_le_left _ _
  have hγ₀_le_quarter : γ₀ ≤ rho q * (1 - Real.exp (-η)) / 4 := min_le_right _ _
  have hchoose_ge_one : 1 ≤ Nat.choose (q + 1) 2 := by
    simpa using Nat.choose_le_choose 2 (by omega : 2 ≤ q + 1)
  set M : ℝ := 2 * (q : ℝ) * (Nat.choose (q + 1) 2 : ℝ)
  have hM_ge_two : 2 ≤ M := by
    have hq_real : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hc_real : (1 : ℝ) ≤ (Nat.choose (q + 1) 2 : ℝ) := by exact_mod_cast hchoose_ge_one
    dsimp only [M]; nlinarith
  have hM_pos : 0 < M := by linarith
  have hζ_eq : ζ = γ₀ ^ 2 / M := zetaChoice_def q ε
  have hζ_pos : 0 < ζ := by rw [hζ_eq]; positivity
  have hζ_lt_one : ζ < 1 := by
    rw [hζ_eq, div_lt_one hM_pos]
    nlinarith [hγ₀_le_half]
  have hγ_eq : γ = γ₀ := by
    change Real.sqrt (M * ζ) = γ₀
    rw [hζ_eq, mul_div_cancel₀ _ hM_pos.ne', Real.sqrt_sq hγ₀_pos.le]
  have hrho_sub_gt : rho q * Real.exp (-η) < rho q - 2 * γ := by
    linarith [mul_pos hrho_pos h1_sub_exp_pos, hγ_eq, hγ₀_le_quarter]
  have hrho_exp_pos : 0 < rho q * Real.exp (-η) := mul_pos hrho_pos (Real.exp_pos _)
  have hrho_sub_pos : 0 < rho q - 2 * γ := hrho_exp_pos.trans hrho_sub_gt
  have hinv_lt : 1 / (rho q - 2 * γ) < (1 / rho q) * Real.exp η :=
    (one_div_lt_one_div_of_lt hrho_exp_pos hrho_sub_gt).trans_eq
      (by rw [Real.exp_neg]; field_simp [hrho_pos.ne', (Real.exp_pos η).ne'])
  have hlog_lt : Real.log (1 / (rho q - 2 * γ)) < Real.log (1 / rho q) + η := by
    have hlt := Real.log_lt_log (one_div_pos.mpr hrho_sub_pos) hinv_lt
    rwa [Real.log_mul (one_div_pos.mpr hrho_pos).ne' (Real.exp_pos η).ne', Real.log_exp] at hlt
  have hratio_lt :
      (1 - ε) * Real.log (1 / (rho q - 2 * γ)) / Real.log (1 / rho q) < 1 - ε / 2 := by
    have hdiv := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlog_lt h1ε_pos) hlog_pos
    have hrhs_eq : (1 - ε) * (Real.log (1 / rho q) + η) / Real.log (1 / rho q) = 1 - 3 * ε / 4 := by
      dsimp only [η]; field_simp [hlog_pos.ne', h1ε_pos.ne']; ring
    linarith
  exact ⟨hζ_pos, hζ_lt_one, hγ_eq ▸ hγ₀_pos, by linarith [hγ_eq, hγ₀_le_half],
    hrho_sub_pos, hratio_lt⟩

/-- Rejection power lower bound: under `q * δ ≤ γ` and `\eqref{eq:zeta-choice}`,
$(\rho_q - \gamma - q \delta)^\ell \ge (d - 1)^{-1 + \varepsilon / 2}$. -/
theorem reject_power_ge_rpow {q d : ℕ} (hq : 1 ≤ q) (hd : 1 < d) {ε γ δ : ℝ}
    (hε₁ : ε < 1 / 2) (hγ₀ : 0 ≤ γ) (hrho_sub : 0 < rho q - 2 * γ)
    (hzeta_choice :
      (1 - ε) * Real.log (1 / (rho q - 2 * γ)) / Real.log (1 / rho q) < 1 - ε / 2)
    (hδ_le : (q : ℝ) * δ ≤ γ) :
    let ℓ := Nat.floor ((1 - ε) * Real.log ((d : ℝ) - 1) / Real.log (1 / rho q))
    ((d : ℝ) - 1) ^ (-1 + ε / 2) ≤ (rho q - γ - (q : ℝ) * δ) ^ ℓ := by
  intro ℓ
  have hd_sub_ge_one : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd_sub_pos : 0 < (d : ℝ) - 1 := by linarith
  have hlog_d_nn : 0 ≤ Real.log ((d : ℝ) - 1) := Real.log_nonneg hd_sub_ge_one
  have hlog_rho_pos : 0 < Real.log (1 / rho q) := log_one_div_rho_pos hq
  have h1ε_pos : 0 < 1 - ε := by linarith
  set x : ℝ := (1 - ε) * Real.log ((d : ℝ) - 1) / Real.log (1 / rho q)
  have hℓ_le_x : (ℓ : ℝ) ≤ x := Nat.floor_le (by positivity)
  have hstep1 : (rho q - 2 * γ) ^ ℓ ≤ (rho q - γ - (q : ℝ) * δ) ^ ℓ :=
    pow_le_pow_left₀ hrho_sub.le (by linarith) ℓ
  have hstep2 : (rho q - 2 * γ) ^ x ≤ (rho q - 2 * γ) ^ ℓ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hrho_sub (by linarith [rho_lt_one hq]) hℓ_le_x
  have hexp_ge : (-1 + ε / 2) * Real.log ((d : ℝ) - 1) ≤ Real.log (rho q - 2 * γ) * x := by
    have hlog_inv : Real.log (rho q - 2 * γ) = -Real.log (1 / (rho q - 2 * γ)) := by
      rw [one_div, Real.log_inv, neg_neg]
    rw [hlog_inv, show -Real.log (1 / (rho q - 2 * γ)) * x =
      -((1 - ε) * Real.log (1 / (rho q - 2 * γ)) / Real.log (1 / rho q)) *
        Real.log ((d : ℝ) - 1) by dsimp only [x]; ring]
    exact mul_le_mul_of_nonneg_right (by linarith) hlog_d_nn
  have hstep3 : ((d : ℝ) - 1) ^ (-1 + ε / 2) ≤ (rho q - 2 * γ) ^ x := by
    rw [Real.rpow_def_of_pos hd_sub_pos, Real.rpow_def_of_pos hrho_sub,
      mul_comm (Real.log ((d : ℝ) - 1))]
    exact Real.exp_le_exp.mpr hexp_ge
  exact (hstep3.trans hstep2).trans hstep1

/-- Asymptotic exponent comparison (`\eqref{eq:count-exponent-comparison}`): for all sufficiently
large $d$, $c_{q, \zeta} h t \ln(d - 1) / (d - 1) \le \beta h p / 4$. -/
theorem eventually_count_exponent_comparison {q : ℕ} (hq : 1 ≤ q) {ε c β : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (hc : 0 < c) (hβ : 0 < β) :
    ∃ D₁ : ℕ, 2 ≤ D₁ ∧ ∀ d : ℕ, D₁ ≤ d → ∀ h : ℕ,
      let ℓ := Nat.floor ((1 - ε) * Real.log ((d : ℝ) - 1) / Real.log (1 / rho q))
      let t := ℓ ^ 2
      let p := ((d : ℝ) - 1) ^ (-1 + ε / 2)
      c * ((h : ℝ) * (t : ℝ) * Real.log ((d : ℝ) - 1) / ((d : ℝ) - 1)) ≤
        β * (h : ℝ) * p / 4 := by
  have hlog_rho_pos : 0 < Real.log (1 / rho q) := log_one_div_rho_pos hq
  have h1ε_pos : 0 < 1 - ε := by linarith
  set K : ℝ := c * (1 - ε) ^ 2 / (Real.log (1 / rho q)) ^ 2
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have htend :
      Tendsto (fun x : ℝ ↦ Real.log x ^ ((3 : ℕ) : ℝ) / x ^ (ε / 2)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ)
      (by positivity : 0 < ε / 2)).tendsto_div_nhds_zero
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (by positivity : 0 < (β / 4) / K)))
  refine ⟨max 3 (Nat.ceil X₁ + 1), by omega, fun d hd h ↦ ?_⟩
  intro ℓ t p
  set x : ℝ := (d : ℝ) - 1
  have hx_ge_two : 2 ≤ x := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (le_max_left 3 _).trans hd
    dsimp only [x]; linarith
  have hx_pos : 0 < x := by linarith
  have hx_ge_X₁ : X₁ ≤ x := by
    have hcast : (Nat.ceil X₁ : ℝ) + 1 ≤ (d : ℝ) := by
      exact_mod_cast (le_max_right 3 _).trans hd
    dsimp only [x]; linarith [Nat.le_ceil X₁]
  have hlog_x_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsmall : K * ((Real.log x) ^ 3 / x ^ (ε / 2)) ≤ β / 4 := by
    have hlt := hX₁ x hx_ge_X₁
    rw [Real.rpow_natCast (Real.log x) 3] at hlt
    linarith [(lt_div_iff₀ hK_pos).mp hlt]
  have hℓ_le : (ℓ : ℝ) ≤ (1 - ε) * Real.log x / Real.log (1 / rho q) :=
    Nat.floor_le (by positivity)
  have ht_le : (t : ℝ) ≤ (1 - ε) ^ 2 / (Real.log (1 / rho q)) ^ 2 * (Real.log x) ^ 2 := by
    have ht_cast : (t : ℝ) = (ℓ : ℝ) ^ 2 := by dsimp only [t]; push_cast; rfl
    rw [ht_cast]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg ℓ) hℓ_le 2).trans_eq (by ring)
  have hp_pos : 0 < p := Real.rpow_pos_of_pos hx_pos _
  have hx_inv_eq : 1 / x = p / x ^ (ε / 2) := by
    dsimp only [p]
    rw [← Real.rpow_sub hx_pos, show (-1 + ε / 2) - ε / 2 = (-1 : ℝ) by ring,
      Real.rpow_neg_one, one_div]
  have hunit : c * ((t : ℝ) * Real.log x / x) ≤ β * p / 4 := by
    calc
      c * ((t : ℝ) * Real.log x / x) = c * (t : ℝ) * Real.log x * (1 / x) := by ring
      _ ≤ c * ((1 - ε) ^ 2 / (Real.log (1 / rho q)) ^ 2 * (Real.log x) ^ 2) *
            Real.log x * (1 / x) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le hc.le) hlog_x_pos.le)
            (by positivity)
      _ = K * ((Real.log x) ^ 3 / x ^ (ε / 2)) * p := by rw [hx_inv_eq]; dsimp only [K]; ring
      _ ≤ β * p / 4 := by linarith [mul_le_mul_of_nonneg_right hsmall hp_pos.le]
  calc
    c * ((h : ℝ) * (t : ℝ) * Real.log x / x)
      = (h : ℝ) * (c * ((t : ℝ) * Real.log x / x)) := by ring
    _ ≤ (h : ℝ) * (β * p / 4) := mul_le_mul_of_nonneg_left hunit (Nat.cast_nonneg h)
    _ = β * (h : ℝ) * p / 4 := by ring

private theorem sum_range_pow_mul_one_sub (r : ℝ) :
    ∀ m : ℕ, (∑ j ∈ Finset.range m, r ^ j) * (1 - r) = 1 - r ^ m
  | 0 => by simp
  | m + 1 => by rw [Finset.sum_range_succ, add_mul, sum_range_pow_mul_one_sub r m, pow_succ]; ring

private theorem half_le_one_sub_exp_neg {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have h1x_pos : 0 < 1 + x := by linarith
  have hexp_neg_le : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ h1x_pos (by linarith [Real.add_one_le_exp x])
  have hfrac : x / 2 ≤ 1 - 1 / (1 + x) := by
    rw [show 1 - 1 / (1 + x) = x / (1 + x) by field_simp [h1x_pos.ne']; ring]
    exact div_le_div_of_nonneg_left hx₀ h1x_pos (by linarith)
  linarith

/-- Uniform geometric series tail bound: for all sufficiently large $d$, $\kappa \ge 1$ and
$\sum_{\kappa < h \le n} \exp(-\beta h p / 4) < 1$ uniformly for every $n \in \mathbb{N}$. -/
theorem eventually_geom_tail_lt_one {ε β : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    ∃ D₂ : ℕ, 2 ≤ D₂ ∧ ∀ d : ℕ, D₂ ≤ d →
      let κ := Nat.floor (β * ((d : ℝ) - 1) / (4 * (2 - β)))
      let p := ((d : ℝ) - 1) ^ (-1 + ε / 2)
      1 ≤ κ ∧ ∀ n : ℕ, (∑ h ∈ Finset.Ioc κ n, Real.exp (-(β * (h : ℝ) * p / 4))) < 1 := by
  have h2β_pos : 0 < 2 - β := by linarith
  set c₀ : ℝ := β ^ 2 / (32 * (2 - β))
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  set s : ℝ := (1 - ε / 2) / (ε / 2)
  have htend_x :
      Tendsto (fun x : ℝ ↦ (x ^ (ε / 2)) ^ s * Real.exp (-c₀ * x ^ (ε / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s c₀ hc₀_pos).comp
      (tendsto_rpow_atTop (by positivity : 0 < ε / 2))
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp
    (htend_x.eventually (gt_mem_nhds (by positivity : 0 < β / 8)))
  let D₂ : ℕ := max 2 (Nat.ceil (max X₂ (8 * (2 - β) / β)) + 1)
  refine ⟨D₂, le_max_left 2 _, fun d hd ↦ ?_⟩
  intro κ p
  set x : ℝ := (d : ℝ) - 1
  have hx_ge_max : max X₂ (8 * (2 - β) / β) ≤ x := by
    have hcast : (Nat.ceil (max X₂ (8 * (2 - β) / β)) : ℝ) + 1 ≤ (d : ℝ) := by
      exact_mod_cast (le_max_right 2 _).trans hd
    dsimp only [x]; linarith [Nat.le_ceil (max X₂ (8 * (2 - β) / β))]
  have hx_ge_X₂ : X₂ ≤ x := (le_max_left _ _).trans hx_ge_max
  have hx_ge_κ : 8 * (2 - β) / β ≤ x := (le_max_right _ _).trans hx_ge_max
  have hx_ge_one : (1 : ℝ) ≤ x :=
    ((one_le_div hβ₀).mpr (by linarith)).trans hx_ge_κ
  have hx_pos : 0 < x := by linarith
  have hquot_ge_two : 2 ≤ β * x / (4 * (2 - β)) := by
    rw [le_div_iff₀ (by positivity : 0 < 4 * (2 - β))]
    linarith [(div_le_iff₀ hβ₀).mp hx_ge_κ]
  refine ⟨(Nat.one_le_floor_iff _).mpr (by linarith), fun n ↦ ?_⟩
  have hκ_lower : β * x / (8 * (2 - β)) ≤ (κ : ℝ) := by
    have hfloor := (Nat.sub_one_lt_floor (β * x / (4 * (2 - β)))).le
    have h2eq : β * x / (4 * (2 - β)) = 2 * (β * x / (8 * (2 - β))) := by
      field_simp [h2β_pos.ne']; ring
    linarith
  have hp_pos : 0 < p := Real.rpow_pos_of_pos hx_pos _
  have hp_le_one : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx_ge_one (by linarith)
  set r : ℝ := Real.exp (-(β * p / 4))
  have hr_pos : 0 < r := Real.exp_pos _
  have h1_sub_r_ge : β * p / 8 ≤ 1 - r := by
    linarith [half_le_one_sub_exp_neg (by positivity : 0 ≤ β * p / 4)
      (by nlinarith : β * p / 4 ≤ 1)]
  have h1_sub_r_pos : 0 < 1 - r := lt_of_lt_of_le (by positivity) h1_sub_r_ge
  have hsum_le :
      (∑ h ∈ Finset.Ioc κ n, Real.exp (-(β * (h : ℝ) * p / 4))) ≤ r ^ κ / (1 - r) := by
    have hterm_eq : ∀ h : ℕ, Real.exp (-(β * (h : ℝ) * p / 4)) = r ^ h := fun h ↦ by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    simp_rw [hterm_eq]
    rcases le_or_gt n κ with hnκ | hκn
    · rw [Finset.Ioc_eq_empty_of_le hnκ, Finset.sum_empty]; positivity
    · let m : ℕ := n - κ
      have hbij : (∑ h ∈ Finset.Ioc κ n, r ^ h) = ∑ j ∈ Finset.range m, r ^ (κ + 1 + j) :=
        Finset.sum_bij (fun h _ ↦ h - (κ + 1))
          (fun h hh ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ioc] at hh; omega))
          (fun h₁ hh₁ h₂ hh₂ _ ↦ by rw [Finset.mem_Ioc] at hh₁ hh₂; omega)
          (fun j hj ↦ ⟨κ + 1 + j, Finset.mem_Ioc.mpr ⟨by omega,
            by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
          (fun h hh ↦ by rw [show κ + 1 + (h - (κ + 1)) = h by rw [Finset.mem_Ioc] at hh; omega])
      rw [hbij, show (∑ j ∈ Finset.range m, r ^ (κ + 1 + j)) =
          r ^ (κ + 1) * ∑ j ∈ Finset.range m, r ^ j by simp_rw [pow_add, ← Finset.mul_sum],
        le_div_iff₀ h1_sub_r_pos, mul_assoc, sum_range_pow_mul_one_sub r m]
      have hrm_nn : 0 ≤ r ^ m := pow_nonneg hr_pos.le m
      calc
        r ^ (κ + 1) * (1 - r ^ m) ≤ r ^ (κ + 1) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr_pos.le _)
        _ = r ^ κ * r := by rw [mul_one, pow_succ]
        _ ≤ r ^ κ * 1 := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr_pos.le _)
        _ = r ^ κ := mul_one _
  have hrκ_le : r ^ κ ≤ Real.exp (-c₀ * x ^ (ε / 2)) := by
    have hrκ_eq : r ^ κ = Real.exp (-(β * (κ : ℝ) * p / 4)) := by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hxp : x * p = x ^ (ε / 2) := by
      dsimp only [p]; conv_lhs => arg 1; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    have hexp_bound : c₀ * x ^ (ε / 2) ≤ β * (κ : ℝ) * p / 4 := by
      calc
        c₀ * x ^ (ε / 2) = (β / 4) * (β * x / (8 * (2 - β))) * p := by
          rw [← hxp]; dsimp only [c₀]; field_simp [h2β_pos.ne']; ring
        _ ≤ (β / 4) * (κ : ℝ) * p :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hκ_lower (by positivity)) hp_pos.le
        _ = β * (κ : ℝ) * p / 4 := by ring
    rw [hrκ_eq]; exact Real.exp_le_exp.mpr (by linarith)
  have hp_inv : 1 / p = (x ^ (ε / 2)) ^ s := by
    have hrpow_mul : (x ^ (ε / 2)) ^ s = x ^ (1 - ε / 2) := by
      rw [← Real.rpow_mul hx_pos.le]; congr 1; dsimp only [s]
      field_simp [(by positivity : ε / 2 ≠ 0)]
    dsimp only [p]
    rw [hrpow_mul, show (-1 : ℝ) + ε / 2 = -(1 - ε / 2) by ring,
      Real.rpow_neg hx_pos.le, one_div, inv_inv]
  calc
    (∑ h ∈ Finset.Ioc κ n, Real.exp (-(β * (h : ℝ) * p / 4)))
      ≤ r ^ κ / (1 - r) := hsum_le
    _ ≤ r ^ κ / (β * p / 8) :=
        div_le_div_of_nonneg_left (pow_nonneg hr_pos.le κ) (by positivity) h1_sub_r_ge
    _ ≤ Real.exp (-c₀ * x ^ (ε / 2)) / (β * p / 8) :=
        div_le_div_of_nonneg_right hrκ_le (by positivity)
    _ = (8 / β) * ((x ^ (ε / 2)) ^ s * Real.exp (-c₀ * x ^ (ε / 2))) := by
        rw [← hp_inv]; field_simp [hβ₀.ne', hp_pos.ne']
    _ < (8 / β) * (β / 8) := mul_lt_mul_of_pos_left (hX₂ x hx_ge_X₂) (by positivity)
    _ = 1 := by field_simp [hβ₀.ne']

/-! ### Union bound, graph uncolorability, and equal-part codegree threshold upper bound -/

/-- For every fixed $q \ge 1$ and $0 < \varepsilon < 1 / 2$, there exists $K_0 \ge 1$ such that
for all $k \ge K_0$, every finite graph $G$ with minimum $q$-codegree at least
$\lceil \exp((1 + 2 \varepsilon) k \ln(1 / \rho_q)) \rceil$ is not $\{k \star q\}$-choosable. -/
theorem exists_not_isLambdaChoosable_equalParts {q : ℕ} (hq : 1 ≤ q) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ (k : ℕ) (hk : 1 ≤ k), K₀ ≤ k →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
        Nat.ceil (Real.exp ((1 + 2 * ε) * (k : ℝ) * Real.log (1 / rho q))) ≤ minCodegree G q →
        ¬ IsLambdaChoosable G (equalParts k q hk hq) := by
  let ζ : ℝ := zetaChoice q ε
  let γ : ℝ := Real.sqrt (2 * (q : ℝ) * (Nat.choose (q + 1) 2 : ℝ) * ζ)
  obtain ⟨hζ₀, hζ₁, hγ₀, hγ₁, hrho_2γ, hzeta_ineq⟩ := zetaChoice_spec hq hε₀ hε₁
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let β : ℝ := (1 - γ) / ((q : ℝ) + 1)
  have hβ₀ : 0 < β := div_pos (by linarith) (by positivity)
  have hβ₁ : β ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h2β_pos : 0 < 2 - β := by linarith
  let c : ℝ := 8 * (q : ℝ) * (2 - β) / (β * ζ)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  obtain ⟨D₁, hD₁_ge, hD₁⟩ := eventually_count_exponent_comparison hq hε₀ hε₁ hc_pos hβ₀
  obtain ⟨D₂, _, hD₂⟩ := eventually_geom_tail_lt_one hε₀ hε₁ hβ₀ hβ₁
  have hlog_rho_pos : 0 < Real.log (1 / rho q) := log_one_div_rho_pos hq
  have h12ε_pos : 0 < (1 + 2 * ε) * Real.log (1 / rho q) := by positivity
  have hgap_pos : 0 < ε * (1 - 2 * ε) := mul_pos hε₀ (by linarith)
  let D_req : ℝ := max (max (D₁ : ℝ) (D₂ : ℝ)) (8 * (2 - β) / (β * ζ) + 1)
  let k_D : ℕ := Nat.ceil (Real.log (2 * D_req) / ((1 + 2 * ε) * Real.log (1 / rho q)))
  let k_ℓ : ℕ := Nat.ceil (((1 - ε) * Real.log 2 / Real.log (1 / rho q)) / (ε * (1 - 2 * ε)))
  let k_δ : ℕ := Nat.ceil ((q : ℝ) / γ)
  let K₀ : ℕ := max (max 1 k_D) (max k_ℓ k_δ)
  refine ⟨K₀, (le_max_left 1 k_D).trans (le_max_left _ _), fun k hk hK₀ {V} _ G hd_le ↦ ?_⟩
  classical
  have hk_D : k_D ≤ k := ((le_max_right 1 k_D).trans (le_max_left _ _)).trans hK₀
  have hk_ℓ : k_ℓ ≤ k := ((le_max_left k_ℓ k_δ).trans (le_max_right _ _)).trans hK₀
  have hk_δ : k_δ ≤ k := ((le_max_right k_ℓ k_δ).trans (le_max_right _ _)).trans hK₀
  let E : ℝ := Real.exp ((1 + 2 * ε) * (k : ℝ) * Real.log (1 / rho q))
  let d : ℕ := Nat.ceil E
  have hD_req_ge_two : 2 ≤ D_req := by
    have : (2 : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD₁_ge
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hE_ge_two_D : 2 * D_req ≤ E := by
    have hk_real : Real.log (2 * D_req) / ((1 + 2 * ε) * Real.log (1 / rho q)) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hk_D)
    rw [← Real.exp_log (by positivity : 0 < 2 * D_req)]
    exact Real.exp_le_exp.mpr (by linarith [(div_le_iff₀ h12ε_pos).mp hk_real])
  have hd_real_ge_D : D_req ≤ (d : ℝ) := by linarith [Nat.le_ceil E]
  have hd_sub_ge_half_E : E / 2 ≤ (d : ℝ) - 1 := by linarith [Nat.le_ceil E]
  have hd_ge_D₁ : D₁ ≤ d := by
    exact_mod_cast ((le_max_left _ _).trans (le_max_left _ _)).trans hd_real_ge_D
  have hd_ge_D₂ : D₂ ≤ d := by
    exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)).trans hd_real_ge_D
  have hd_gt_one : 1 < d := by omega
  have hd_sub_ge_θ : 8 * (2 - β) / (β * ζ) ≤ (d : ℝ) - 1 := by
    linarith [(le_max_right _ _).trans hd_real_ge_D]
  let ℓ : ℕ := Nat.floor ((1 - ε) * Real.log ((d : ℝ) - 1) / Real.log (1 / rho q))
  have hk_le_ℓ : k ≤ ℓ := by
    have hlog_d_ge :
        (1 + 2 * ε) * (k : ℝ) * Real.log (1 / rho q) - Real.log 2 ≤ Real.log ((d : ℝ) - 1) := by
      rw [← show Real.log (E / 2) = (1 + 2 * ε) * (k : ℝ) * Real.log (1 / rho q) - Real.log 2 by
        rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]]
      exact Real.log_le_log (by positivity) hd_sub_ge_half_E
    have hk_ℓ_real :
        ((1 - ε) * Real.log 2 / Real.log (1 / rho q)) / (ε * (1 - 2 * ε)) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hk_ℓ)
    have hgap_ineq :
        (1 - ε) * Real.log 2 / Real.log (1 / rho q) ≤ ε * (1 - 2 * ε) * (k : ℝ) := by
      linarith [(div_le_iff₀ hgap_pos).mp hk_ℓ_real]
    have hquot_ge : (k : ℝ) ≤ (1 - ε) * Real.log ((d : ℝ) - 1) / Real.log (1 / rho q) := by
      have h1 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog_d_ge (by linarith : 0 ≤ 1 - ε)) hlog_rho_pos.le
      have h2 : (1 - ε) * ((1 + 2 * ε) * (k : ℝ) * Real.log (1 / rho q) - Real.log 2) /
          Real.log (1 / rho q) =
          (k : ℝ) + ε * (1 - 2 * ε) * (k : ℝ) -
            (1 - ε) * Real.log 2 / Real.log (1 / rho q) := by
        field_simp [hlog_rho_pos.ne']; ring
      linarith
    exact (Nat.le_floor_iff ((Nat.cast_nonneg k).trans hquot_ge)).mpr hquot_ge
  have hℓ₁ : 1 ≤ ℓ := hk.trans hk_le_ℓ
  let t : ℕ := ℓ ^ 2
  have ht₁ : 1 ≤ t := by dsimp only [t]; nlinarith
  have hℓ_le_t : ℓ ≤ t := by dsimp only [t]; nlinarith
  let δ : ℝ := ((ℓ : ℝ) - 1) / (t : ℝ)
  have hqδ_le_γ : (q : ℝ) * δ ≤ γ := by
    have hk_δ_real : (q : ℝ) / γ ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk_δ)
    have hq_le_γk : (q : ℝ) ≤ γ * (k : ℝ) := by linarith [(div_le_iff₀ hγ₀).mp hk_δ_real]
    have hk_le_ℓ_real : (k : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hk_le_ℓ
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ₁
    have hδ_le_inv : δ ≤ 1 / (ℓ : ℝ) := by
      dsimp only [δ, t]; push_cast
      have hsub : (ℓ : ℝ) - 1 ≤ (ℓ : ℝ) := by linarith
      exact (div_le_div_of_nonneg_right hsub (sq_nonneg (ℓ : ℝ))).trans_eq
        (by field_simp [hℓ_pos.ne'])
    calc
      (q : ℝ) * δ ≤ (q : ℝ) * (1 / (ℓ : ℝ)) :=
        mul_le_mul_of_nonneg_left hδ_le_inv (Nat.cast_nonneg q)
      _ ≤ (γ * (ℓ : ℝ)) * (1 / (ℓ : ℝ)) :=
        mul_le_mul_of_nonneg_right (hq_le_γk.trans (mul_le_mul_of_nonneg_left hk_le_ℓ_real hγ₀.le))
          (by positivity)
      _ = γ := by field_simp [hℓ_pos.ne']
  let p : ℝ := ((d : ℝ) - 1) ^ (-1 + ε / 2)
  have hp_le_rej : p ≤ (rho q - γ - (q : ℝ) * δ) ^ ℓ :=
    reject_power_ge_rpow hq hd_gt_one hε₁ hγ₀.le hrho_2γ hzeta_ineq hqδ_le_γ
  have hrej_base_nn : 0 ≤ rho q - γ - (q : ℝ) * δ := by linarith
  obtain ⟨hκ_ge_one, htail_lt⟩ := hD₂ d hd_ge_D₂
  let κ : ℕ := Nat.floor (β * ((d : ℝ) - 1) / (4 * (2 - β)))
  let θ : ℝ := 4 * (q : ℝ) * (t : ℝ) * (2 - β) / (β * ζ * ((d : ℝ) - 1))
  have hθ_le : θ ≤ (q : ℝ) * (t : ℝ) / 2 := by
    have hd_sub_pos : 0 < (d : ℝ) - 1 := by linarith
    have hdiv_le : 4 * (2 - β) / (β * ζ * ((d : ℝ) - 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      linarith [(div_le_iff₀ (mul_pos hβ₀ hζ₀)).mp hd_sub_ge_θ]
    calc
      θ = (q : ℝ) * (t : ℝ) * (4 * (2 - β) / (β * ζ * ((d : ℝ) - 1))) := by dsimp only [θ]; ring
      _ ≤ (q : ℝ) * (t : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = (q : ℝ) * (t : ℝ) / 2 := by ring
  obtain ⟨v, hv⟩ :=
    exists_nonincreasing_weightedDeg_equiv (cliqueAuxGraph G q) (cliqueEdgeWeight G q)
  let n : ℕ := Fintype.card V
  intro hchoos_k
  have hchoos_ℓ : IsLambdaChoosable G (equalParts ℓ q hℓ₁ hq) :=
    isLambdaChoosable_equalParts_mono hk hℓ₁ hq hk_le_ℓ hchoos_k
  let F : ℕ → Finset (Fin q → Fin t → Finset V) := fun h ↦
    (restrictedTupleFinset v q t h θ).filter (fun R_tup ↦
      β * (h : ℝ) / 2 ≤
        (((rejectionSet (containerTuple G v ζ R_tup) γ ∩ initialSegment v h).card : ℕ) : ℝ))
  let Ev : ℕ → (Fin q → Fin t → Finset V) → Finset (ListConfig V q t ℓ) := fun h R_tup ↦
    Finset.univ.filter (fun ω : ListConfig V q t ℓ ↦
      SurvivesOnPrefix G v ζ γ R_tup h (configListAssignment ω))
  have huniv_sub :
      (Finset.univ : Finset (ListConfig V q t ℓ)) ⊆
        (Finset.Ioc κ n).biUnion (fun h ↦ (F h).biUnion (Ev h)) := by
    intro ω _
    have hcol : G.HasListColoring (configListAssignment ω) :=
      (isLambdaChoosable_iff_forall_type.mp hchoos_ℓ) (Fin q × Fin t) (configListAssignment ω)
        (isLambdaAssignment_configListAssignment hℓ₁ hq ω)
    obtain ⟨T, hT_valid, hT_not_rej⟩ :=
      exists_valid_not_isRejectedAt_of_hasListColoring v ζ hcol
    let h := prefixIndex G d v ζ γ β θ T
    obtain ⟨hh_gt, hh_le, hh_R, hh_T⟩ := isGoodPrefixIndex_iff.mp
      (prefixIndex_spec hq ht₁ hd_le hd_gt_one hv hζ₀ hT_valid hγ₁ hκ_ge_one)
    let R_tup := restrictTuple T (initialSegment v h)
    have hR_mem : R_tup ∈ F h := Finset.mem_filter.mpr
      ⟨mem_restrictedTupleFinset.mpr
        ⟨fun i j ↦ by dsimp only [R_tup]; rw [restrictTuple_apply]; exact Finset.inter_subset_right,
          by dsimp only [R_tup]; simp_rw [restrictTuple_apply]; exact hh_T⟩,
        by rw [← rejectionSet_containerTuple_inter_initialSegment G v ζ γ T h]; exact hh_R⟩
    have hω_surv : SurvivesOnPrefix G v ζ γ R_tup h (configListAssignment ω) := by
      rw [survivesOnPrefix_restrictTuple_iff, survivesOnPrefix_iff]
      exact fun u _ _ ↦ hT_not_rej u
    exact Finset.mem_biUnion.mpr ⟨h, Finset.mem_Ioc.mpr ⟨hh_gt, hh_le⟩,
      Finset.mem_biUnion.mpr ⟨R_tup, hR_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hω_surv⟩⟩⟩
  have hΩ_pos : (0 : ℝ) < (Fintype.card (ListConfig V q t ℓ) : ℝ) := by
    have hcard : Fintype.card (ListConfig V q t ℓ) = ((Nat.choose t ℓ) ^ q) ^ n := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, card_equalPoolList]
    rw [hcard]
    exact_mod_cast pow_pos (pow_pos (Nat.choose_pos hℓ_le_t) q) n
  have h1_le_sum :
      (1 : ℝ) ≤ ∑ h ∈ Finset.Ioc κ n, ∑ R_tup ∈ F h,
        uniformProb (fun ω : ListConfig V q t ℓ ↦
          SurvivesOnPrefix G v ζ γ R_tup h (configListAssignment ω)) := by
    have hcard_nat : Fintype.card (ListConfig V q t ℓ) ≤
        ∑ h ∈ Finset.Ioc κ n, ∑ R_tup ∈ F h, (Ev h R_tup).card :=
      (Finset.card_univ.symm.le.trans (Finset.card_le_card huniv_sub)).trans
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
    have hdiv := (div_le_div_iff_of_pos_right hΩ_pos).mpr
      (by exact_mod_cast hcard_nat : (Fintype.card (ListConfig V q t ℓ) : ℝ) ≤
        ∑ h ∈ Finset.Ioc κ n, ∑ R_tup ∈ F h, ((Ev h R_tup).card : ℝ))
    rw [div_self hΩ_pos.ne'] at hdiv
    refine hdiv.trans_eq ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun R_tup _ ↦ (uniformProb_eq_card_filter_div _).symm
  have hsum_le_tail :
      (∑ h ∈ Finset.Ioc κ n, ∑ R_tup ∈ F h,
        uniformProb (fun ω : ListConfig V q t ℓ ↦
          SurvivesOnPrefix G v ζ γ R_tup h (configListAssignment ω))) ≤
        ∑ h ∈ Finset.Ioc κ n, Real.exp (-(β * (h : ℝ) * p / 4)) := by
    refine Finset.sum_le_sum fun h hh ↦ ?_
    rcases Finset.mem_Ioc.mp hh with ⟨hh_gt, hh_le⟩
    have hF_card :
        ((F h).card : ℝ) ≤
          Real.exp (c * ((h : ℝ) * (t : ℝ) * Real.log ((d : ℝ) - 1) / ((d : ℝ) - 1))) :=
      (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _) :
        ((F h).card : ℝ) ≤ ((restrictedTupleFinset v q t h θ).card : ℝ)).trans
        (card_restrictedTupleFinset_le_exp v hq ht₁ hd_gt_one hζ₀ hζ₁ hβ₀ hβ₁ hθ_le hh_gt hh_le)
    have hexp_cmp := hD₁ d hd_ge_D₁ h
    have hexp_rej :
        Real.exp (-(β * (h : ℝ) * ((rho q - γ - (q : ℝ) * δ) ^ ℓ) / 2)) ≤
          Real.exp (-(β * (h : ℝ) * p / 2)) :=
      Real.exp_le_exp.mpr (by
        have hmul := mul_le_mul_of_nonneg_left hp_le_rej (by positivity : 0 ≤ β * (h : ℝ))
        linarith)
    calc
      (∑ R_tup ∈ F h,
          uniformProb (fun ω : ListConfig V q t ℓ ↦
            SurvivesOnPrefix G v ζ γ R_tup h (configListAssignment ω)))
        ≤ ∑ _R_tup ∈ F h, Real.exp (-(β * (h : ℝ) * p / 2)) :=
          Finset.sum_le_sum fun R_tup hR ↦
            (uniformProb_survivesOnPrefix_le ht₁ hℓ_le_t v hrej_base_nn R_tup
              (Finset.mem_filter.mp hR).2).trans hexp_rej
      _ = ((F h).card : ℝ) * Real.exp (-(β * (h : ℝ) * p / 2)) := by simp
      _ ≤ Real.exp (c * ((h : ℝ) * (t : ℝ) * Real.log ((d : ℝ) - 1) / ((d : ℝ) - 1))) *
            Real.exp (-(β * (h : ℝ) * p / 2)) :=
          mul_le_mul_of_nonneg_right hF_card (Real.exp_pos _).le
      _ = Real.exp (c * ((h : ℝ) * (t : ℝ) * Real.log ((d : ℝ) - 1) / ((d : ℝ) - 1)) +
            -(β * (h : ℝ) * p / 2)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(β * (h : ℝ) * p / 4)) := Real.exp_le_exp.mpr (by linarith)
  linarith [htail_lt n]

/-- Explicit exponential ceiling upper bound on the equal-part codegree threshold: for every
fixed $q \ge 1$ and every $0 < \varepsilon < 1 / 2$, for all sufficiently large $k$,
$f(\{k \star q\}) \le \lceil \exp((1 + 2 \varepsilon) k \ln(1 / \rho_q)) \rceil$. -/
theorem codegreeThreshold_equalParts_le_ceil_exp {q : ℕ} (hq : 1 ≤ q) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ (k : ℕ) (hk : 1 ≤ k), K₀ ≤ k →
      codegreeThreshold (equalParts k q hk hq) ≤
        ((Nat.ceil (Real.exp ((1 + 2 * ε) * (k : ℝ) * Real.log (1 / rho q))) : ℕ) : ℕ∞) := by
  obtain ⟨K₀, hK₀, hnot⟩ := exists_not_isLambdaChoosable_equalParts.{0} hq hε₀ hε₁
  refine ⟨K₀, hK₀, fun k hk hk_ge ↦ ?_⟩
  rw [codegreeThreshold_le_coe_iff.{0}]
  intro V _ G _ hd_le
  rw [numParts_equalParts] at hd_le
  exact hnot k hk hk_ge G hd_le

/-- Asymptotic upper bound on the equal-part codegree threshold: for every fixed $q \ge 1$ and
every $\varepsilon > 0$, there exists $K_0 \ge 1$ such that for all $k \ge K_0$, there exists a
finite threshold $d \in \mathbb{N}$ with $f(\{k \star q\}) = d$ and
$d \le \rho_q^{-(1 + \varepsilon) k}$. -/
theorem exists_codegreeThreshold_equalParts_le_rho_rpow {q : ℕ} (hq : 1 ≤ q) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ (k : ℕ) (hk : 1 ≤ k), K₀ ≤ k →
      ∃ d : ℕ, codegreeThreshold (equalParts k q hk hq) = (d : ℕ∞) ∧
        (d : ℝ) ≤ (rho q) ^ (-(1 + ε) * (k : ℝ)) := by
  let ε' : ℝ := min (ε / 4) (1 / 4)
  have hε'₀ : 0 < ε' := lt_min (by positivity) (by norm_num)
  have hε'₁ : ε' < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have h2ε'_le : 2 * ε' ≤ ε / 2 := by linarith [min_le_left (ε / 4) (1 / 4)]
  obtain ⟨K₁, hK₁, hceil_bound⟩ := codegreeThreshold_equalParts_le_ceil_exp hq hε'₀ hε'₁
  have hrho_pos : 0 < rho q := rho_pos hq
  have hlog_pos : 0 < Real.log (1 / rho q) := log_one_div_rho_pos hq
  have hden_pos : 0 < (ε / 2) * Real.log (1 / rho q) := by positivity
  let K₂ : ℕ := Nat.ceil (Real.log 2 / ((ε / 2) * Real.log (1 / rho q)))
  refine ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), fun k hk hk_ge ↦ ?_⟩
  let D_k : ℕ := Nat.ceil (Real.exp ((1 + 2 * ε') * (k : ℝ) * Real.log (1 / rho q)))
  have hthr_le : codegreeThreshold (equalParts k q hk hq) ≤ (D_k : ℕ∞) :=
    hceil_bound k hk ((le_max_left K₁ K₂).trans hk_ge)
  obtain ⟨d, hd_eq⟩ := ENat.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (ENat.natCast_ne_top D_k) hthr_le)
  refine ⟨d, hd_eq.symm, ?_⟩
  have hd_real_le : (d : ℝ) ≤ (D_k : ℝ) := by exact_mod_cast Nat.cast_le.mp (hd_eq ▸ hthr_le)
  set X : ℝ := (1 + 2 * ε') * (k : ℝ) * Real.log (1 / rho q)
  have hexp_ge_one : 1 ≤ Real.exp X := Real.one_le_exp (by dsimp only [X]; positivity)
  have hDk_le_two_exp : (D_k : ℝ) ≤ 2 * Real.exp X := by
    linarith [Nat.ceil_lt_add_one (Real.exp_pos X).le]
  have hk₂_real : Real.log 2 / ((ε / 2) * Real.log (1 / rho q)) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right K₁ K₂).trans hk_ge)
  have hlog2_le : Real.log 2 ≤ (ε / 2) * (k : ℝ) * Real.log (1 / rho q) := by
    linarith [(div_le_iff₀ hden_pos).mp hk₂_real]
  have hexp_cmp : Real.log 2 + X ≤ (1 + ε) * (k : ℝ) * Real.log (1 / rho q) := by
    dsimp only [X]
    linarith [mul_le_mul_of_nonneg_right h2ε'_le
      (by positivity : 0 ≤ (k : ℝ) * Real.log (1 / rho q))]
  calc
    (d : ℝ) ≤ 2 * Real.exp X := hd_real_le.trans hDk_le_two_exp
    _ = Real.exp (Real.log 2 + X) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ Real.exp ((1 + ε) * (k : ℝ) * Real.log (1 / rho q)) := Real.exp_le_exp.mpr hexp_cmp
    _ = (rho q) ^ (-(1 + ε) * (k : ℝ)) := by
        rw [Real.rpow_def_of_pos hrho_pos, one_div, Real.log_inv]; congr 1; ring

/-- Asymptotic upper bound $f(\{k \star q\}) \le \rho_q^{-(1 + o(1)) k}$ on the equal-part
codegree threshold. -/
theorem thm_equal_upper_enat {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ (k : ℕ) (hk : 1 ≤ k), K₀ ≤ k →
      ∃ d : ℕ, codegreeThreshold (equalParts k q hk hq) = (d : ℕ∞) ∧
        (d : ℝ) ≤ (rho q) ^ (-(1 + ε) * (k : ℝ)) :=
  exists_codegreeThreshold_equalParts_le_rho_rpow hq hε

end Papers.arxiv_2608_16740
