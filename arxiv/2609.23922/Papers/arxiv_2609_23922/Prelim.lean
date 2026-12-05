module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Oh Woo, "Rényi stability of $B_h$ sets:
   a two-order phase diagram and sharp deletion principles", arXiv:2609.23922,
   https://arxiv.org/abs/2609.23922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23922.Defs

/-!
# Rényi Stability of $B_h$ Sets: Universe Invariance and Preliminary Propositions

This module formalizes the universe-invariance, monotonicity, moment, deficit, and zero-deficit
results of Jae Oh Woo's paper *"Rényi stability of $B_h$ sets: a two-order
phase diagram and sharp deletion principles"* (`arXiv:2609.23922`).

## Main declarations

* `Papers.arxiv_2609_23922.sidonDeletionCost_le_extremalListStability`,
  `Papers.arxiv_2609_23922.extremalListStabilityZ_le_extremalListStability`,
  `Papers.arxiv_2609_23922.extremalListStability_mono`,
  `Papers.arxiv_2609_23922.extremalListStabilityZ_mono`:
  universe-smallness reduction via countable generated subgroups and monotonicity of
  $\Phi^{[g]}_{\alpha,\beta,D,h}(C)$ and $\Phi^{\mathbb{Z},[g]}_{\alpha,\beta,D,h}(C)$.
* `Papers.arxiv_2609_23922.renyiMoment_multisetLaw_le_of_lt_one`,
  `Papers.arxiv_2609_23922.renyiMoment_multisetLaw_le_of_one_lt`,
  `Papers.arxiv_2609_23922.renyiMoment_multisetLaw_two_eq`,
  `Papers.arxiv_2609_23922.realRenyiMoment_multisetLaw_two_eq`:
  Rényi moment bounds $M_\alpha(U_h) \le P_\alpha^h$ ($0 < \alpha < 1$),
  $M_\alpha(U_h) \le (h!)^{\alpha - 1} P_\alpha^h$ ($\alpha > 1$), and the exact second-order
  identity $M_\alpha(U_2) = 2^{\alpha - 1} P_\alpha^2 + (1 - 2^{\alpha - 1}) P_{2\alpha}$.
* `Papers.arxiv_2609_23922.renyiDeficit_nonneg`,
  `Papers.arxiv_2609_23922.renyiDeficit_eq_zero_iff`,
  `Papers.arxiv_2609_23922.renyiDeficit_comp`,
  `Papers.arxiv_2609_23922.renyiMoment_eq_mul_exp_renyiDeficit`,
  `Papers.arxiv_2609_23922.shannonDeficit_two_eq_doubling`:
  nonnegativity, strict injectivity equality case, coarsening monotonicity, moment-deficit
  factorization, and second-order Shannon deficit doubling identity.
* `Papers.arxiv_2609_23922.listDeficit_eq_zero_iff`,
  `Papers.arxiv_2609_23922.listSidonDeficit_eq_zero_iff`,
  `Papers.arxiv_2609_23922.extremalListStability_zero_eq`:
  characterization $\Delta^{[g]}_{\alpha,f}(X) = 0 \iff \mathrm{supp}\, X$ is
  $(f, g)$-admissible and $\Phi^{[g]}_{\alpha,\beta,D,h}(0) = 0$.

## Source correspondence

* `\label{sec:prelim}` of
  `arXiv:2609.23922`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal
open Finset

namespace Papers.arxiv_2609_23922

private lemma ennreal_tsum_prod' {α β : Type*} (f : α × β → ℝ≥0∞) :
    (∑' p : α × β, f p) = ∑' (a) (b), f (a, b) := tsum_prod'

private lemma ennreal_tsum_comm {α β : Type*} (f : α → β → ℝ≥0∞) :
    (∑' (a) (b), f a b) = ∑' (b) (a), f a b := tsum_comm

private lemma ennreal_tsum_mul_tsum {α β : Type*} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    (∑' a, f a) * (∑' b, g b) = ∑' p : α × β, f p.1 * g p.2 := by
  rw [ennreal_tsum_prod', ← ENNReal.tsum_mul_right]
  exact tsum_congr fun a ↦ ENNReal.tsum_mul_left.symm

private lemma ennreal_tsum_add {α : Type*} (f g : α → ℝ≥0∞) :
    (∑' a, (f a + g a)) = ∑' a, f a + ∑' a, g a :=
  Summable.tsum_add CompleteLattice.summable CompleteLattice.summable

private lemma ennreal_tsum_le_tsum {α : Type*} {f g : α → ℝ≥0∞} (h : ∀ a, f a ≤ g a) :
    (∑' a, f a) ≤ ∑' a, g a :=
  CompleteLattice.summable.tsum_le_tsum h CompleteLattice.summable

private lemma ennreal_tsum_lt_tsum {α : Type*} {f g : α → ℝ≥0∞} (i : α)
    (hfi : (∑' x, f x) ≠ ∞) (h : ∀ a, f a ≤ g a) (hi : f i < g i) :
    (∑' x, f x) < ∑' x, g x :=
  ENNReal.tsum_lt_tsum hfi h hi

private lemma ennreal_tsum_ite_eq {α : Type*} (a : α) (f : α → ℝ≥0∞)
    (d : ∀ _x, Decidable (_x = a)) :
    (∑' x, @ite _ (x = a) (d x) (f x) 0) = f a :=
  (tsum_eq_single a fun _x hx ↦ ite_eq_right hx).trans (ite_eq_left rfl)

/-! ### Universe Invariance and Extremal Stability Monotonicity -/

section UniverseInvarianceAndMonotonicity

private lemma countable_addSubgroup_closure {G : Type*} [AddCommGroup G]
    (s : Set G) (hs : s.Countable) : Countable (AddSubgroup.closure s) := by
  have : Countable s := hs.to_subtype
  let f : s ⊕ s → G := Sum.elim (fun x : s ↦ (x : G)) (fun x : s ↦ -(x : G))
  let eval : List (s ⊕ s) → G := fun l ↦ (l.map f).sum
  have heval_mem : ∀ l : List (s ⊕ s), eval l ∈ AddSubgroup.closure s := fun l ↦ by
    induction l with
    | nil => simp [eval, zero_mem]
    | cons x l ih =>
      rcases x with x | x
      · exact add_mem (AddSubgroup.subset_closure x.2) ih
      · exact add_mem (neg_mem (AddSubgroup.subset_closure x.2)) ih
  have heval_neg : ∀ l : List (s ⊕ s), -eval l = eval (l.reverse.map Sum.swap) := fun l ↦ by
    induction l with
    | nil => simp [eval]
    | cons x l ih =>
      simp only [eval, List.map_cons, List.sum_cons, List.reverse_cons, List.map_append,
        List.sum_append] at ih ⊢
      rw [neg_add_rev, ih]; rcases x with x | x <;> simp [f]
  let K : AddSubgroup G :=
    { carrier := Set.range eval, zero_mem' := ⟨[], rfl⟩
      add_mem' := fun ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ ↦ ⟨l₁ ++ l₂, by simp [eval, ← h₁, ← h₂]⟩
      neg_mem' := fun ⟨l, hl⟩ ↦ ⟨l.reverse.map Sum.swap, by rw [← hl, heval_neg]⟩ }
  have hle : AddSubgroup.closure s ≤ K :=
    (AddSubgroup.closure_le (K := K)).mpr fun x hx ↦ ⟨[Sum.inl ⟨x, hx⟩], by simp [eval, f]⟩
  exact Function.Surjective.countable
    (f := fun l ↦ (⟨eval l, heval_mem l⟩ : AddSubgroup.closure s))
    fun ⟨x, hx⟩ ↦ by obtain ⟨l, rfl⟩ := hle hx; exact ⟨l, Subtype.ext rfl⟩

private lemma symSum_map_of_addSubgroup {G G₀ : Type*} [AddCommGroup G] [AddCommGroup G₀]
    (H : AddSubgroup G) (φ : H ≃+ G₀) (toG₀ : G → G₀)
    (htoG₀ : ∀ x (hx : x ∈ H), toG₀ x = φ ⟨x, hx⟩) {h : ℕ} (u : Sym G h)
    (hu : ∀ a ∈ u, a ∈ H) : symSum h (u.map toG₀) = toG₀ (symSum h u) := by
  have hsum_mem : symSum h u ∈ H := multiset_sum_mem_addSubgroup H u.1 hu
  rw [htoG₀ (symSum h u) hsum_mem]
  obtain ⟨a, rfl⟩ : ∃ a : Fin h → G, tupleToSym h a = u := by
    have hpos : 0 < Nat.card { a : Fin h → G // tupleToSym h a = u } := tupleMultiplicity_pos u
    rw [Nat.card_pos_iff] at hpos; rcases hpos with ⟨⟨a, ha⟩, _⟩; exact ⟨a, ha⟩
  have haH : ∀ i, a i ∈ H := fun i ↦ hu (a i) ((mem_tupleToSym_iff a (a i)).mpr ⟨i, rfl⟩)
  have hmap_u : (tupleToSym h a).map toG₀ = tupleToSym h (fun i ↦ toG₀ (a i)) := by
    apply Sym.ext; rw [Sym.coe_map, tupleToSym_coe, tupleToSym_coe, Multiset.map_coe, List.map_ofFn]
    rfl
  rw [hmap_u, symSum_tupleToSym]
  have hsum_eq : (⟨symSum h (tupleToSym h a), hsum_mem⟩ : H) = ∑ i, (⟨a i, haH i⟩ : H) := by
    ext; simp [symSum_tupleToSym]
  rw [hsum_eq, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ htoG₀ (a i) (haH i)

private lemma isAddSidonOfOrder_image_iff {G G₀ : Type*} [AddCommGroup G] [AddCommGroup G₀]
    (H : AddSubgroup G) (φ : H ≃+ G₀) (toG₀ : G → G₀)
    (htoG₀ : ∀ x (hx : x ∈ H), toG₀ x = φ ⟨x, hx⟩) {B : Set G} (hBH : B ⊆ H)
    {h g : ℕ} : Set.IsAddSidonOfOrder (toG₀ '' B) h g ↔ Set.IsAddSidonOfOrder B h g := by
  classical
  have hinjH : Set.InjOn toG₀ (H : Set G) := fun x hx y hy hxy ↦
    Subtype.mk.inj (φ.injective ((htoG₀ x hx).symm.trans (hxy.trans (htoG₀ y hy))))
  refine ⟨fun h0 z F hF ↦ ?_, fun hB z₀ F₀ hF₀ ↦ ?_⟩
  · rcases F.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
    · simp
    · have hzH : z ∈ H := by
        rw [← (hF u₀ hu₀).2]
        exact multiset_sum_mem_addSubgroup H u₀.1 fun a ha ↦ hBH ((hF u₀ hu₀).1 a ha)
      have hinjF : Set.InjOn (Sym.map toG₀ : Sym G h → Sym G₀ h) (F : Set (Sym G h)) :=
        fun u₁ hu₁ u₂ hu₂ ↦ sym_map_injOn (hinjH.mono hBH)
          (fun a ha ↦ (hF u₁ hu₁).1 a ha) (fun a ha ↦ (hF u₂ hu₂).1 a ha)
      rw [← Finset.card_image_of_injOn hinjF]
      refine h0 (toG₀ z) (F.image (Sym.map toG₀)) fun u₀' hu₀' ↦ ?_
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu₀'
      refine ⟨fun b hb ↦ ?_, ?_⟩
      · obtain ⟨a, ha, rfl⟩ := Sym.mem_map.mp hb; exact ⟨a, (hF u hu).1 a ha, rfl⟩
      · change symSum h (u.map toG₀) = toG₀ z
        rw [symSum_map_of_addSubgroup H φ toG₀ htoG₀ u fun a ha ↦ hBH ((hF u hu).1 a ha)]
        exact congrArg toG₀ (hF u hu).2
  · have hpre : ∀ u₀ ∈ F₀, ∃ u : Sym G h, (∀ a ∈ u, a ∈ B) ∧ u.map toG₀ = u₀ := by
      intro u₀ hu₀
      obtain ⟨a₀, rfl⟩ : ∃ a₀ : Fin h → G₀, tupleToSym h a₀ = u₀ := by
        have hpos : 0 < Nat.card { a : Fin h → G₀ // tupleToSym h a = u₀ } :=
          tupleMultiplicity_pos u₀
        rw [Nat.card_pos_iff] at hpos; rcases hpos with ⟨⟨a₀, ha₀⟩, _⟩; exact ⟨a₀, ha₀⟩
      choose a haB haeq using fun i ↦
        (hF₀ (tupleToSym h a₀) hu₀).1 (a₀ i) ((mem_tupleToSym_iff a₀ (a₀ i)).mpr ⟨i, rfl⟩)
      refine ⟨tupleToSym h a, fun x hx ↦ ?_, ?_⟩
      · obtain ⟨i, rfl⟩ := (mem_tupleToSym_iff a x).mp hx; exact haB i
      · apply Sym.ext; rw [Sym.coe_map, tupleToSym_coe, tupleToSym_coe, Multiset.map_coe,
          List.map_ofFn]; congr 1; exact List.ofFn_inj.mpr (funext haeq)
    choose lift hliftB hliftMap using hpre
    let F : Finset (Sym G h) := F₀.attach.image fun u₀ ↦ lift u₀.1 u₀.2
    have hcard : F.card = F₀.card := by
      rw [← F₀.card_attach]
      exact Finset.card_image_of_injective _ fun u₁ u₂ h12 ↦ Subtype.ext
        ((hliftMap u₁.1 u₁.2).symm.trans (h12 ▸ hliftMap u₂.1 u₂.2))
    rw [← hcard]; rcases F₀.eq_empty_or_nonempty with rfl | ⟨_, _⟩
    · simp [F]
    · obtain ⟨⟨z, hzH⟩, rfl⟩ := φ.surjective z₀
      refine hB z F fun u hu ↦ ?_
      obtain ⟨⟨u₁, hu₁⟩, _, rfl⟩ := Finset.mem_image.mp hu
      refine ⟨hliftB u₁ hu₁, ?_⟩
      have hsum1 : symSum h (lift u₁ hu₁) ∈ H :=
        multiset_sum_mem_addSubgroup H (lift u₁ hu₁).1 fun a ha ↦ hBH (hliftB u₁ hu₁ a ha)
      have hmap_sum := symSum_map_of_addSubgroup H φ toG₀ htoG₀ (lift u₁ hu₁)
        fun a ha ↦ hBH (hliftB u₁ hu₁ a ha)
      rw [hliftMap u₁ hu₁] at hmap_sum
      have h2 := (hF₀ u₁ hu₁).2; rw [← symSum_def] at h2; rw [h2, htoG₀ _ hsum1] at hmap_sum
      exact Subtype.mk.inj (φ.injective hmap_sum.symm)

private lemma renyiDeficit_map_sym_eq {G G₀ : Type*} [AddCommGroup G] [AddCommGroup G₀]
    (H : AddSubgroup G) (φ : H ≃+ G₀) (toG₀ : G → G₀)
    (htoG₀ : ∀ x (hx : x ∈ H), toG₀ x = φ ⟨x, hx⟩) (hinjH : Set.InjOn toG₀ (H : Set G))
    {p : PMF G} (hp_supp : p.support ⊆ H) {h g : ℕ} (α : ℝ)
    (hsym_inj : Set.InjOn (Sym.map toG₀ : Sym G h → Sym G₀ h) (multisetLaw p h).support)
    (χ : Sym G h → Fin g) (χ₀ : Sym G₀ h → Fin g)
    (hχ : ∀ u ∈ (multisetLaw p h).support, χ₀ (u.map toG₀) = χ u) :
    renyiDeficit α (fun u₀ ↦ (symSum h u₀, χ₀ u₀)) (p.map toG₀) =
      renyiDeficit α (fun u ↦ (symSum h u, χ u)) p := by
  have h1 : (renyiEntropy α (multisetLaw (p.map toG₀) h)).toReal =
      (renyiEntropy α (multisetLaw p h)).toReal := by
    rw [multisetLaw_map, renyiEntropy_def,
      pmfRenyiEntropy_map_of_injOn (multisetLaw p h) hsym_inj (ENNReal.ofReal α),
      ← renyiEntropy_def]
  have hmap_eq : ((multisetLaw (p.map toG₀) h).map (fun u₀ ↦ (symSum h u₀, χ₀ u₀))) =
      ((multisetLaw p h).map (fun u ↦ (symSum h u, χ u))).map
        (fun z : G × Fin g ↦ (toG₀ z.1, z.2)) := by
    rw [multisetLaw_map, PMF.map_comp, PMF.map_comp]
    ext ⟨z₀, c⟩; simp only [PMF.map_apply]; refine tsum_congr fun u ↦ ?_
    by_cases hu : u ∈ (multisetLaw p h).support
    · have huH : ∀ a ∈ u, a ∈ H := fun a ha ↦
        hp_supp ((mem_support_multisetLaw_iff p h u).mp hu a ha)
      have hpair_eq : (symSum h (u.map toG₀), χ₀ (u.map toG₀)) = (toG₀ (symSum h u), χ u) :=
        Prod.ext (symSum_map_of_addSubgroup H φ toG₀ htoG₀ u huH) (hχ u hu)
      congr 2
    · simp [(PMF.apply_eq_zero_iff _ u).mpr hu]
  have hinj_pair : Set.InjOn (fun z : G × Fin g ↦ (toG₀ z.1, z.2))
      ((multisetLaw p h).map (fun u : Sym G h ↦ (symSum h u, χ u))).support := by
    rintro ⟨z₁, c₁⟩ hz₁ ⟨z₂, c₂⟩ hz₂ hpair
    obtain ⟨u₁, hu₁, hu₁eq⟩ :=
      (PMF.mem_support_map_iff (fun u : Sym G h ↦ (symSum h u, χ u)) (multisetLaw p h)
        (z₁, c₁)).mp hz₁
    obtain ⟨u₂, hu₂, hu₂eq⟩ :=
      (PMF.mem_support_map_iff (fun u : Sym G h ↦ (symSum h u, χ u)) (multisetLaw p h)
        (z₂, c₂)).mp hz₂
    have hz₁H : z₁ ∈ H := by
      rw [← (Prod.mk.inj hu₁eq).1, symSum_def]
      exact multiset_sum_mem_addSubgroup H u₁.1 fun a ha ↦
        hp_supp ((mem_support_multisetLaw_iff p h u₁).mp hu₁ a ha)
    have hz₂H : z₂ ∈ H := by
      rw [← (Prod.mk.inj hu₂eq).1, symSum_def]
      exact multiset_sum_mem_addSubgroup H u₂.1 fun a ha ↦
        hp_supp ((mem_support_multisetLaw_iff p h u₂).mp hu₂ a ha)
    exact Prod.ext (hinjH hz₁H hz₂H (Prod.mk.inj hpair).1) (Prod.mk.inj hpair).2
  have h2 : (renyiEntropy α ((multisetLaw (p.map toG₀) h).map
      (fun u₀ ↦ (symSum h u₀, χ₀ u₀)))).toReal =
      (renyiEntropy α ((multisetLaw p h).map (fun u ↦ (symSum h u, χ u)))).toReal := by
    rw [hmap_eq, renyiEntropy_def,
      pmfRenyiEntropy_map_of_injOn ((multisetLaw p h).map (fun u : Sym G h ↦ (symSum h u, χ u)))
        hinj_pair (ENNReal.ofReal α), ← renyiEntropy_def]
  rw [renyiDeficit_def, renyiDeficit_def, h1, h2]

private lemma renyiMoment_multisetLaw_map_ne_top {G G₀ : Type*} [AddCommGroup G] [AddCommGroup G₀]
    (H : AddSubgroup G) (e : H ≃ G₀) (φ : H ≃+ G₀) (toG₀ : G → G₀)
    (htoG₀ : ∀ x (hx : x ∈ H), toG₀ x = φ ⟨x, hx⟩) (heφ : ∀ y : G₀, φ (e.symm y) = y)
    {p : PMF G} {h : ℕ} {α : ℝ}
    (hsym_inj : Set.InjOn (Sym.map toG₀ : Sym G h → Sym G₀ h) (multisetLaw p h).support)
    (hfin : renyiMoment α (multisetLaw p h) ≠ ⊤) :
    renyiMoment α (multisetLaw (p.map toG₀) h) ≠ ⊤ := by
  by_cases hα0 : 0 < α
  · rw [multisetLaw_map, renyiMoment_map_of_injOn (multisetLaw p h) hsym_inj hα0]; exact hfin
  · have hα_nonpos : α ≤ 0 := not_lt.mp hα0
    have hinf_one : ∀ u : Sym G h, (1 : ℝ≥0∞) ≤ multisetLaw p h u ^ α := fun u ↦ by
      simpa using ENNReal.rpow_le_rpow_of_exponent_ge ((multisetLaw p h).coe_le_one u) hα_nonpos
    have hfin_set : { u : Sym G h | (1 : ℝ≥0∞) ≤ multisetLaw p h u ^ α }.Finite :=
      ENNReal.finite_const_le_of_tsum_ne_top hfin one_ne_zero
    have hfin_sym : Finite (Sym G h) := by
      have h' : ({ u : Sym G h | (1 : ℝ≥0∞) ≤ multisetLaw p h u ^ α } : Set (Sym G h)) =
          Set.univ := Set.eq_univ_of_forall hinf_one
      rw [h'] at hfin_set; exact (Equiv.Set.univ (Sym G h)).finite_iff.mp hfin_set.to_subtype
    have hfin_sym0 : Finite (Sym G₀ h) := by
      rcases eq_or_ne h 0 with rfl | hh0
      · exact @Finite.of_subsingleton _ ⟨fun u v ↦
          (Sym.eq_nil_of_card_zero u).trans (Sym.eq_nil_of_card_zero v).symm⟩
      · have hinj_rep : Function.Injective (fun x : G ↦ Sym.replicate h x) :=
          fun x y (hxy : Sym.replicate h x = Sym.replicate h y) ↦
            (Sym.mem_replicate.mp (hxy ▸ Sym.mem_replicate.mpr ⟨hh0, rfl⟩)).2
        have : Finite G := Finite.of_injective _ hinj_rep
        have : Finite H := Subtype.finite; have : Finite G₀ := Finite.of_equiv H e; infer_instance
    have : Fintype (Sym G₀ h) := Fintype.ofFinite (Sym G₀ h)
    rw [renyiMoment_def, tsum_fintype]
    refine ENNReal.sum_ne_top.mpr fun u₀ _ ↦ ?_
    rcases eq_or_lt_of_le hα_nonpos with rfl | hα_neg
    · simp
    · have hpos0 : 0 < multisetLaw (p.map toG₀) h u₀ := by
        rcases eq_or_ne h 0 with rfl | hh0
        · obtain rfl := Sym.eq_nil_of_card_zero u₀; simp [multisetLaw_apply, tupleMultiplicity_def]
        · have hsupp_univ : ∀ x : G, x ∈ p.support := fun x ↦ by
            by_contra hx
            have h0 : multisetLaw p h (Sym.replicate h x) = 0 :=
              (PMF.apply_eq_zero_iff _ _).mpr fun hmem ↦ hx
                ((mem_support_multisetLaw_iff p h _).mp hmem x (Sym.mem_replicate.mpr ⟨hh0, rfl⟩))
            exact hfin (top_unique ((by rw [h0, ENNReal.zero_rpow_of_neg hα_neg] :
              multisetLaw p h (Sym.replicate h x) ^ α = ⊤) ▸
              le_tsum (fun u ↦ multisetLaw p h u ^ α) (Sym.replicate h x)))
          have hsurj : Function.Surjective toG₀ := fun y ↦
            ⟨(e.symm y).1, (htoG₀ _ (e.symm y).2).trans (heφ y)⟩
          obtain ⟨a₀, rfl⟩ : ∃ a₀ : Fin h → G₀, tupleToSym h a₀ = u₀ := by
            have hpos : 0 < Nat.card { a : Fin h → G₀ // tupleToSym h a = u₀ } :=
              tupleMultiplicity_pos u₀
            rw [Nat.card_pos_iff] at hpos; rcases hpos with ⟨⟨a₀, ha₀⟩, _⟩; exact ⟨a₀, ha₀⟩
          choose a ha using fun i ↦ hsurj (a₀ i)
          have hu_map : (tupleToSym h a).map toG₀ = tupleToSym h a₀ := by
            apply Sym.ext; rw [Sym.coe_map, tupleToSym_coe, tupleToSym_coe, Multiset.map_coe,
              List.map_ofFn]; congr 1; exact List.ofFn_inj.mpr (funext ha)
          have hmem_map : (tupleToSym h a).map toG₀ ∈ (multisetLaw (p.map toG₀) h).support := by
            rw [multisetLaw_map]
            exact (PMF.mem_support_map_iff _ (multisetLaw p h) _).mpr ⟨tupleToSym h a,
              (mem_support_multisetLaw_iff p h _).mpr fun x _ ↦ hsupp_univ x, rfl⟩
          rw [hu_map] at hmem_map
          exact ((multisetLaw (p.map toG₀) h).apply_pos_iff _).mpr hmem_map
      exact ENNReal.rpow_ne_top_of_nonneg' hpos0 ((multisetLaw (p.map toG₀) h).apply_ne_top u₀)

theorem sidonDeletionCost_le_extremalListStability {G : Type*} [AddCommGroup G]
    {g : ℕ} {α β D : ℝ} {h : ℕ} {C : ℝ} {p : PMF G}
    (hwd : RenyiDeficitWellDefined α h p) (hC : listSidonDeficit g α h p ≤ C)
    (hD : renyiEntropy β p ≤ ENNReal.ofReal D) :
    sidonDeletionCost g h p ≤ extremalListStability g α β D h C := by
  classical
  let H : AddSubgroup G := AddSubgroup.closure p.support
  have : Countable H := countable_addSubgroup_closure p.support p.support_countable
  obtain ⟨_, hfNat⟩ := Countable.exists_injective_nat H
  have : Small.{0} H := small_of_injective hfNat
  let G₀ : Type := Shrink.{0} H
  let e : H ≃ G₀ := equivShrink.{0} H
  let instG₀ : AddCommGroup G₀ := e.symm.addCommGroup
  let φ : H ≃+ G₀ := (Equiv.addEquiv e.symm).symm
  let toG₀ : G → G₀ := fun x ↦ if hx : x ∈ H then φ ⟨x, hx⟩ else 0
  have htoG₀ : ∀ x (hx : x ∈ H), toG₀ x = φ ⟨x, hx⟩ := fun x hx ↦ dite_eq_left hx
  have heφ : ∀ y : G₀, φ (e.symm y) = y := fun y ↦ e.apply_symm_apply y
  have hinjH : Set.InjOn toG₀ (H : Set G) := fun x hx y hy hxy ↦
    Subtype.mk.inj (φ.injective ((htoG₀ x hx).symm.trans (hxy.trans (htoG₀ y hy))))
  have hpH : p.support ⊆ H := fun _ hx ↦ AddSubgroup.subset_closure hx
  have hinj_supp : Set.InjOn toG₀ p.support := hinjH.mono hpH
  let p₀ : PMF G₀ := p.map toG₀
  have hsym_inj : Set.InjOn (Sym.map toG₀ : Sym G h → Sym G₀ h) (multisetLaw p h).support :=
    fun u₁ hu₁ u₂ hu₂ ↦ sym_map_injOn hinj_supp
      ((mem_support_multisetLaw_iff p h u₁).mp hu₁) ((mem_support_multisetLaw_iff p h u₂).mp hu₂)
  have hwd₀ : RenyiDeficitWellDefined α h p₀ := by
    rw [renyiDeficitWellDefined_def]
    by_cases hα1 : α = 1
    · subst hα1
      have hwd1 : InformationTheory.pmfShannonEntropy p ≠ ⊤ := by
        have h' := hwd; rw [renyiDeficitWellDefined_def, ite_eq_left rfl] at h'; exact h'
      rw [ite_eq_left rfl, ← InformationTheory.pmfRenyiEntropy_one,
        pmfRenyiEntropy_map_of_injOn p hinj_supp 1, InformationTheory.pmfRenyiEntropy_one]
      exact hwd1
    · rw [renyiDeficitWellDefined_def, ite_eq_right hα1] at hwd; rw [ite_eq_right hα1]
      exact renyiMoment_multisetLaw_map_ne_top H e φ toG₀ htoG₀ heφ hsym_inj hwd
  have hD₀ : renyiEntropy β p₀ ≤ ENNReal.ofReal D := by
    rw [renyiEntropy_def, pmfRenyiEntropy_map_of_injOn p hinj_supp]; exact hD
  have hC₀ : listSidonDeficit g α h p₀ ≤ C := by
    have hEq : listSidonDeficit g α h p₀ = listSidonDeficit g α h p := by
      rw [listSidonDeficit_def, listDeficit_def, listSidonDeficit_def, listDeficit_def]
      congr 1; ext r; simp only [Set.mem_ofPred_eq]
      refine ⟨fun ⟨χ₀, hr⟩ ↦ ⟨fun u ↦ χ₀ (u.map toG₀), hr.trans
        (renyiDeficit_map_sym_eq H φ toG₀ htoG₀ hinjH hpH α hsym_inj
          (fun u ↦ χ₀ (u.map toG₀)) χ₀ fun _ _ ↦ rfl)⟩, fun ⟨χ, hr⟩ ↦ ?_⟩
      rcases eq_or_ne g 0 with rfl | hg0
      · exact False.elim (Fin.elim0 (χ (Sym.replicate h 0)))
      · let χ₀ : Sym G₀ h → Fin g := fun u₀ ↦
          if hu₀ : ∃ u ∈ (multisetLaw p h).support, u.map toG₀ = u₀
          then χ hu₀.choose else ⟨0, Nat.pos_of_ne_zero hg0⟩
        refine ⟨χ₀, hr.trans (renyiDeficit_map_sym_eq H φ toG₀ htoG₀ hinjH hpH α hsym_inj
          χ χ₀ fun u hu ↦ ?_).symm⟩
        have hex : ∃ u' ∈ (multisetLaw p h).support, u'.map toG₀ = u.map toG₀ := ⟨u, hu, rfl⟩
        change (if hu₀ : ∃ u' ∈ (multisetLaw p h).support, u'.map toG₀ = u.map toG₀
          then χ hu₀.choose else ⟨0, Nat.pos_of_ne_zero hg0⟩) = χ u
        rw [dite_eq_left hex]; exact congrArg χ (hsym_inj hex.choose_spec.1 hu hex.choose_spec.2)
    exact hEq ▸ hC
  have hcost : sidonDeletionCost g h p₀ = sidonDeletionCost g h p := by
    rw [sidonDeletionCost_def, deletionCostOn_def, sidonDeletionCost_def, deletionCostOn_def]
    congr 1
    have hp₀_supp : p₀.support = toG₀ '' p.support := PMF.support_map toG₀ p
    have hmeas_img : ∀ B ⊆ p.support, p₀.toOuterMeasure (toG₀ '' B) = p.toOuterMeasure B := by
      intro B hB; rw [PMF.toOuterMeasure_map_apply]
      refine p.toOuterMeasure_apply_eq_of_inter_support_eq ?_
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
      exact ⟨fun ⟨⟨y, hyB, hyx⟩, hx⟩ ↦ ⟨(hinj_supp (hB hyB) hx hyx) ▸ hyB, hx⟩,
        fun ⟨hxB, hx⟩ ↦ ⟨⟨x, hxB, rfl⟩, hx⟩⟩
    congr 1; ext r; simp only [Set.mem_ofPred_eq, isAdmissible_symSum_iff]
    constructor
    · rintro ⟨B₀, hB₀supp, hB₀sidon, rfl⟩
      let B : Set G := p.support ∩ toG₀ ⁻¹' B₀
      have hBsub : B ⊆ p.support := Set.inter_subset_left
      have hBimg : toG₀ '' B = B₀ := by
        ext y; simp only [B, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
        refine ⟨fun ⟨x, ⟨_, hxy⟩, hx_eq⟩ ↦ hx_eq ▸ hxy, fun hy ↦ ?_⟩
        obtain ⟨x, hx, hx_eq⟩ := hp₀_supp ▸ hB₀supp hy
        exact ⟨x, ⟨hx, hx_eq ▸ hy⟩, hx_eq⟩
      refine ⟨B, hBsub, (isAddSidonOfOrder_image_iff H φ toG₀ htoG₀ (hBsub.trans hpH)).mp
        (hBimg ▸ hB₀sidon), ?_⟩
      rw [← hmeas_img B hBsub, hBimg]
    · rintro ⟨B, hBsub, hBsidon, rfl⟩
      refine ⟨toG₀ '' B, hp₀_supp ▸ Set.image_mono hBsub,
        (isAddSidonOfOrder_image_iff H φ toG₀ htoG₀ (hBsub.trans hpH)).mpr hBsidon, ?_⟩
      rw [hmeas_img B hBsub]
  rw [← hcost, extremalListStability_def]
  exact le_csSup ⟨1, fun r ⟨_, _, p', _, _, _, hr⟩ ↦ hr ▸ deletionCostOn_le_one _ _ p'⟩
    ⟨G₀, instG₀, p₀, hwd₀, hC₀, hD₀, rfl⟩

theorem extremalListStabilityZ_le_extremalListStability (g : ℕ) (α β D : ℝ) (h : ℕ) (C : ℝ) :
    extremalListStabilityZ g α β D h C ≤ extremalListStability g α β D h C := by
  rw [extremalListStabilityZ_def]
  set SZ := { r : ℝ | ∃ p : PMF ℤ, RenyiDeficitWellDefined α h p ∧ listSidonDeficit g α h p ≤ C ∧
    renyiEntropy β p ≤ ENNReal.ofReal D ∧ r = sidonDeletionCost g h p }
  by_cases hne : SZ.Nonempty
  · exact csSup_le hne fun _ ⟨p, hwd, hC, hD, hr⟩ ↦
      hr ▸ sidonDeletionCost_le_extremalListStability hwd hC hD
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty, extremalListStability_def]
    exact Real.sSup_nonneg fun _ ⟨_, _, p', _, _, _, hr⟩ ↦ hr ▸ deletionCostOn_nonneg _ _ p'

theorem extremalListStability_mono (g : ℕ) (α β D : ℝ) (h : ℕ) {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) :
    extremalListStability g α β D h C₁ ≤ extremalListStability g α β D h C₂ := by
  rw [extremalListStability_def, extremalListStability_def]
  set S₁ := { r : ℝ | ∃ (G : Type) (_ : AddCommGroup G) (p : PMF G),
    RenyiDeficitWellDefined α h p ∧ listSidonDeficit g α h p ≤ C₁ ∧
      renyiEntropy β p ≤ ENNReal.ofReal D ∧ r = sidonDeletionCost g h p }
  by_cases hne : S₁.Nonempty
  · exact csSup_le_csSup ⟨1, fun _ ⟨_, _, p', _, _, _, hr⟩ ↦ hr ▸ deletionCostOn_le_one _ _ p'⟩
      hne fun _ ⟨G', instG', p', hwd, hC₁, hD, hr⟩ ↦ ⟨G', instG', p', hwd, hC₁.trans hC, hD, hr⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact Real.sSup_nonneg fun _ ⟨_, _, p', _, _, _, hr⟩ ↦ hr ▸ deletionCostOn_nonneg _ _ p'

theorem extremalListStabilityZ_mono (g : ℕ) (α β D : ℝ) (h : ℕ) {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) :
    extremalListStabilityZ g α β D h C₁ ≤ extremalListStabilityZ g α β D h C₂ := by
  rw [extremalListStabilityZ_def, extremalListStabilityZ_def]
  set S₁ := { r : ℝ | ∃ p : PMF ℤ, RenyiDeficitWellDefined α h p ∧ listSidonDeficit g α h p ≤ C₁ ∧
    renyiEntropy β p ≤ ENNReal.ofReal D ∧ r = sidonDeletionCost g h p }
  by_cases hne : S₁.Nonempty
  · exact csSup_le_csSup ⟨1, fun _ ⟨p', _, _, _, hr⟩ ↦ hr ▸ deletionCostOn_le_one _ _ p'⟩
      hne fun _ ⟨p', hwd, hC₁, hD, hr⟩ ↦ ⟨p', hwd, hC₁.trans hC, hD, hr⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact Real.sSup_nonneg fun _ ⟨p', _, _, _, hr⟩ ↦ hr ▸ deletionCostOn_nonneg _ _ p'

end UniverseInvarianceAndMonotonicity

/-! ### Preliminary Moment, Deficit, and Zero-Deficit Results -/

section SectionTwoPropositions

private lemma add_rpow_lt_rpow_add_of_one_lt {a b : ℝ≥0∞} {α : ℝ}
    (ha0 : 0 < a) (hatop : a ≠ ⊤) (hb0 : 0 < b) (hbtop : b ≠ ⊤) (hα : 1 < α) :
    a ^ α + b ^ α < (a + b) ^ α := by
  have hab_top : a + b ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hatop, hbtop⟩
  have ha_lt : a < a + b := ENNReal.lt_add_right hatop hb0.ne'
  have hb_lt : b < a + b := add_comm a b ▸ ENNReal.lt_add_right hbtop ha0.ne'
  have ha_pow : a ^ α < a * (a + b) ^ (α - 1) := by
    conv_lhs => rw [show α = 1 + (α - 1) by ring, ENNReal.rpow_add 1 (α - 1) ha0.ne' hatop,
      ENNReal.rpow_one]
    exact ENNReal.mul_lt_mul_right ha0.ne' hatop (ENNReal.rpow_lt_rpow ha_lt (sub_pos.mpr hα))
  have hb_pow : b ^ α < b * (a + b) ^ (α - 1) := by
    conv_lhs => rw [show α = 1 + (α - 1) by ring, ENNReal.rpow_add 1 (α - 1) hb0.ne' hbtop,
      ENNReal.rpow_one]
    exact ENNReal.mul_lt_mul_right hb0.ne' hbtop (ENNReal.rpow_lt_rpow hb_lt (sub_pos.mpr hα))
  calc a ^ α + b ^ α < a * (a + b) ^ (α - 1) + b * (a + b) ^ (α - 1) :=
        ENNReal.add_lt_add ha_pow hb_pow
    _ = (a + b) * (a + b) ^ (α - 1) := (add_mul a b _).symm
    _ = (a + b) ^ α := by
        conv_rhs => rw [show α = 1 + (α - 1) by ring,
          ENNReal.rpow_add 1 (α - 1) (ha0.trans ha_lt).ne' hab_top, ENNReal.rpow_one]

private lemma rpow_add_lt_add_rpow_of_lt_one {a b : ℝ≥0∞} {α : ℝ}
    (ha0 : 0 < a) (hatop : a ≠ ⊤) (hb0 : 0 < b) (hbtop : b ≠ ⊤) (hα0 : 0 < α) (hα1 : α < 1) :
    (a + b) ^ α < a ^ α + b ^ α := by
  have hstrict := add_rpow_lt_rpow_add_of_one_lt (ENNReal.rpow_pos ha0 hatop)
    (ENNReal.rpow_ne_top_of_nonneg hα0.le hatop) (ENNReal.rpow_pos hb0 hbtop)
    (ENNReal.rpow_ne_top_of_nonneg hα0.le hbtop) ((one_lt_inv₀ hα0).mpr hα1)
  rw [ENNReal.rpow_rpow_inv hα0.ne', ENNReal.rpow_rpow_inv hα0.ne'] at hstrict
  exact (ENNReal.rpow_lt_rpow hstrict hα0).trans_eq (ENNReal.rpow_inv_rpow hα0.ne' _)

private lemma tsum_split_two {X : Type*} (f : X → ℝ≥0∞) {x₁ x₂ : X} (hne : x₁ ≠ x₂) :
    ∑' x, f x = f x₁ + f x₂ + ∑' x, @ite _ (x = x₂) (Classical.propDecidable _) 0
      (@ite _ (x = x₁) (Classical.propDecidable _) 0 (f x)) := by
  have h1 := tsum_eq_add_tsum_ite (f := f) x₁
  have h2 := tsum_eq_add_tsum_ite (f := fun x ↦ @ite _ (x = x₁) (Classical.propDecidable _) 0 (f x))
    x₂
  have hite : @ite ℝ≥0∞ (x₂ = x₁) (Classical.propDecidable _) 0 (f x₂) = f x₂ := by simp [hne.symm]
  rw [h1]; erw [h2]; rw [hite, add_assoc]

private lemma tsum_split_two_rpow {X : Type*} (f : X → ℝ≥0∞) {x₁ x₂ : X}
    (hne : x₁ ≠ x₂) {α : ℝ} (hα : 0 < α) :
    ∑' x, f x ^ α = f x₁ ^ α + f x₂ ^ α + ∑' x, (@ite _ (x = x₂) (Classical.propDecidable _) 0
      (@ite _ (x = x₁) (Classical.propDecidable _) 0 (f x))) ^ α := by
  rw [tsum_split_two (fun x ↦ f x ^ α) hne]; congr 1
  exact tsum_congr fun x ↦ by
    by_cases h2 : x = x₂ <;> by_cases h1 : x = x₁ <;> simp [h2, h1, ENNReal.zero_rpow_of_pos hα]

private lemma rpow_tsum_lt_tsum_rpow_of_two_pos {X : Type*} (f : X → ℝ≥0∞) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hfin : ∑' x, f x ^ α ≠ ⊤)
    {x₁ x₂ : X} (hne : x₁ ≠ x₂) (hx₁ : 0 < f x₁) (hx₂ : 0 < f x₂) :
    (∑' x, f x) ^ α < ∑' x, f x ^ α := by
  classical
  have hf_top : ∑' x, f x ≠ ⊤ := fun htop ↦ hfin (top_unique
    (by simpa [htop, ENNReal.top_rpow_of_pos hα0] using rpow_tsum_le_tsum_rpow f hα0 hα1.le))
  let tail : X → ℝ≥0∞ := fun x ↦ @ite _ (x = x₂) (Classical.propDecidable _) 0
    (@ite _ (x = x₁) (Classical.propDecidable _) 0 (f x))
  have hsplit_pow := tsum_split_two_rpow f hne hα0
  have hR_top : ∑' x, tail x ^ α ≠ ⊤ := fun htop ↦ hfin (by rw [hsplit_pow, htop, add_top])
  have hbin := rpow_add_lt_add_rpow_of_lt_one hx₁ (ne_top_of_le_ne_top hf_top (le_tsum f x₁))
    hx₂ (ne_top_of_le_ne_top hf_top (le_tsum f x₂)) hα0 hα1
  calc (∑' x, f x) ^ α = (f x₁ + f x₂ + ∑' x, tail x) ^ α := by rw [tsum_split_two f hne]
    _ ≤ (f x₁ + f x₂) ^ α + (∑' x, tail x) ^ α := ENNReal.rpow_add_le_add_rpow _ _ hα0.le hα1.le
    _ ≤ (f x₁ + f x₂) ^ α + ∑' x, tail x ^ α :=
        add_le_add_right (rpow_tsum_le_tsum_rpow tail hα0 hα1.le) _
    _ < (f x₁ ^ α + f x₂ ^ α) + ∑' x, tail x ^ α := ENNReal.add_lt_add_right hR_top hbin
    _ = ∑' x, f x ^ α := hsplit_pow.symm

private lemma tsum_rpow_lt_rpow_tsum_of_two_pos {X : Type*} (f : X → ℝ≥0∞) {α : ℝ}
    (hα : 1 < α) (hfin : ∑' x, f x ≠ ⊤)
    {x₁ x₂ : X} (hne : x₁ ≠ x₂) (hx₁ : 0 < f x₁) (hx₂ : 0 < f x₂) :
    ∑' x, f x ^ α < (∑' x, f x) ^ α := by
  classical
  have hα0 : 0 < α := zero_lt_one.trans hα
  let tail : X → ℝ≥0∞ := fun x ↦ @ite _ (x = x₂) (Classical.propDecidable _) 0
    (@ite _ (x = x₁) (Classical.propDecidable _) 0 (f x))
  have hsplit_f : ∑' x, f x = f x₁ + f x₂ + ∑' x, tail x := tsum_split_two f hne
  have htail_top : ∑' x, tail x ≠ ⊤ := fun htop ↦ hfin (by rw [hsplit_f, htop, add_top])
  have hR_top : (∑' x, tail x) ^ α ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hα0.le htail_top
  have hbin := add_rpow_lt_rpow_add_of_one_lt hx₁ (ne_top_of_le_ne_top hfin (le_tsum f x₁))
    hx₂ (ne_top_of_le_ne_top hfin (le_tsum f x₂)) hα
  calc ∑' x, f x ^ α = f x₁ ^ α + f x₂ ^ α + ∑' x, tail x ^ α := tsum_split_two_rpow f hne hα0
    _ ≤ f x₁ ^ α + f x₂ ^ α + (∑' x, tail x) ^ α :=
        add_le_add_right (tsum_rpow_le_rpow_tsum tail hα.le) _
    _ < (f x₁ + f x₂) ^ α + (∑' x, tail x) ^ α := ENNReal.add_lt_add_right hR_top hbin
    _ ≤ (f x₁ + f x₂ + ∑' x, tail x) ^ α := ENNReal.add_rpow_le_rpow_add _ _ hα.le
    _ = (∑' x, f x) ^ α := by rw [hsplit_f]

private lemma tsum_iidTuplePMF_rpow {G : Type*} (p : PMF G) (h : ℕ) {α : ℝ} (hα : 0 < α) :
    (∑' a : Fin h → G, iidTuplePMF p h a ^ α) = powerSum α p ^ h := by
  induction h with
  | zero =>
    rw [pow_zero]
    exact (tsum_eq_single Fin.elim0 fun a ha ↦ False.elim (ha (Subsingleton.elim _ _))).trans
      (by simp [ENNReal.one_rpow])
  | succ h ih =>
    rw [pow_succ', ← ih, ← (finConsEquiv G h).tsum_eq fun a : Fin (h + 1) → G ↦
      iidTuplePMF p (h + 1) a ^ α, ennreal_tsum_prod']
    have hpt : ∀ (x : G) (a : Fin h → G),
        iidTuplePMF p (h + 1) (finConsEquiv G h (x, a)) ^ α =
          p x ^ α * iidTuplePMF p h a ^ α := fun x a ↦ by
      simp only [finConsEquiv_apply, iidTuplePMF_apply, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
      exact ENNReal.mul_rpow_of_nonneg _ _ hα.le
    simp_rw [hpt, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, powerSum_def]

private lemma tsum_fiber_iidTuplePMF_rpow {G : Type*} (p : PMF G) {h : ℕ}
    (u : Sym G h) (d : ∀ a : Fin h → G, Decidable (tupleToSym h a = u)) (α : ℝ) :
    (∑' a : Fin h → G, @ite _ (tupleToSym h a = u) (d a) (iidTuplePMF p h a ^ α) 0) =
      (tupleMultiplicity u : ℝ≥0∞) * (((u : Multiset G).map p).prod) ^ α := by
  have hcongr :
      (∑' a : Fin h → G, @ite _ (tupleToSym h a = u) (d a) (iidTuplePMF p h a ^ α) 0) =
      ∑' a : Fin h → G, @ite _ (tupleToSym h a = u) (d a) (((u : Multiset G).map p).prod ^ α) 0 :=
    tsum_congr fun a ↦ by
      by_cases ha : tupleToSym h a = u
      · subst ha; rw [iidTuplePMF_apply, ← prod_tupleToSym]
      · simp [ha]
  exact hcongr.trans (tsum_tupleFiber_const u d _)

private lemma multisetLaw_rpow_eq {G : Type*} (p : PMF G) {h : ℕ} (u : Sym G h)
    {α : ℝ} (hα : 0 < α) :
    multisetLaw p h u ^ α =
      (tupleMultiplicity u : ℝ≥0∞) ^ (α - 1) *
        ((tupleMultiplicity u : ℝ≥0∞) * (((u : Multiset G).map p).prod) ^ α) := by
  have hc0 : (tupleMultiplicity u : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (tupleMultiplicity_pos u))
  rw [multisetLaw_apply, ENNReal.mul_rpow_of_nonneg _ _ hα.le]
  have hpow : (tupleMultiplicity u : ℝ≥0∞) ^ α =
      (tupleMultiplicity u : ℝ≥0∞) ^ (α - 1) * (tupleMultiplicity u : ℝ≥0∞) := by
    conv_lhs => rw [show α = (α - 1) + 1 by ring,
      ENNReal.rpow_add (α - 1) 1 hc0 (ENNReal.natCast_ne_top _), ENNReal.rpow_one]
  rw [hpow, mul_assoc]

/-- For $0 < \alpha < 1$, the Rényi moment of $U_h$ satisfies $M_\alpha(U_h) \le P_\alpha^h$. -/
theorem renyiMoment_multisetLaw_le_of_lt_one {G : Type*} (p : PMF G) (h : ℕ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    renyiMoment α (multisetLaw p h) ≤ powerSum α p ^ h := by
  classical
  rw [renyiMoment_def, ← tsum_iidTuplePMF_rpow p h hα0]
  have hswap : (∑' a : Fin h → G, iidTuplePMF p h a ^ α) =
      ∑' u : Sym G h, ∑' a : Fin h → G,
        if tupleToSym h a = u then iidTuplePMF p h a ^ α else 0 := by
    rw [tsum_comm]; exact tsum_congr fun a ↦ ((tsum_eq_single (tupleToSym h a) fun u hu ↦
      ite_eq_right hu.symm).trans (ite_eq_left rfl)).symm
  rw [hswap]; refine tsum_le_tsum fun u ↦ ?_
  rw [multisetLaw_rpow_eq p u hα0, tsum_fiber_iidTuplePMF_rpow p u _ α]
  have h1c : (1 : ℝ≥0∞) ≤ tupleMultiplicity u := by exact_mod_cast tupleMultiplicity_pos u
  exact (mul_le_mul_of_nonneg_right
    (ENNReal.rpow_le_one_of_one_le_of_neg h1c (sub_neg.mpr hα1)) zero_le).trans_eq (one_mul _)

/-- For $\alpha > 1$, the Rényi moment of $U_h$ satisfies
$M_\alpha(U_h) \le (h!)^{\alpha - 1} P_\alpha^h$. -/
theorem renyiMoment_multisetLaw_le_of_one_lt {G : Type*} (p : PMF G) (h : ℕ)
    {α : ℝ} (hα : 1 < α) :
    renyiMoment α (multisetLaw p h) ≤ (h.factorial : ℝ≥0∞) ^ (α - 1) * powerSum α p ^ h := by
  classical
  have hα0 : 0 < α := zero_lt_one.trans hα
  rw [renyiMoment_def, ← tsum_iidTuplePMF_rpow p h hα0, ← ENNReal.tsum_mul_left]
  have hswap :
      (∑' a : Fin h → G, (h.factorial : ℝ≥0∞) ^ (α - 1) * iidTuplePMF p h a ^ α) =
      ∑' u : Sym G h, ∑' a : Fin h → G,
        if tupleToSym h a = u
        then (h.factorial : ℝ≥0∞) ^ (α - 1) * iidTuplePMF p h a ^ α else 0 := by
    rw [tsum_comm]; exact tsum_congr fun a ↦ ((tsum_eq_single (tupleToSym h a) fun u hu ↦
      ite_eq_right hu.symm).trans (ite_eq_left rfl)).symm
  rw [hswap]; refine tsum_le_tsum fun u ↦ ?_
  have hfact_pull : (∑' a : Fin h → G,
      if tupleToSym h a = u then (h.factorial : ℝ≥0∞) ^ (α - 1) * iidTuplePMF p h a ^ α else 0) =
      (h.factorial : ℝ≥0∞) ^ (α - 1) *
        ∑' a : Fin h → G, if tupleToSym h a = u then iidTuplePMF p h a ^ α else 0 := by
    rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun a ↦ by split_ifs <;> simp
  rw [hfact_pull, multisetLaw_rpow_eq p u hα0, tsum_fiber_iidTuplePMF_rpow p u _ α]
  have hcfac : (tupleMultiplicity u : ℝ≥0∞) ≤ h.factorial := by
    exact_mod_cast tupleMultiplicity_le_factorial u
  exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hcfac (sub_nonneg.mpr hα.le)) zero_le

private lemma rpow_two_mul_eq {x : ℝ≥0∞} {α : ℝ} (hα : 0 < α) :
    x ^ (2 * α) = x ^ α * x ^ α := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [ENNReal.zero_rpow_of_pos hα, ENNReal.zero_rpow_of_pos (mul_pos two_pos hα)]
  · rcases eq_or_ne x ⊤ with rfl | hxtop
    · simp [ENNReal.top_rpow_of_pos hα, ENNReal.top_rpow_of_pos (mul_pos two_pos hα)]
    · rw [show 2 * α = α + α by ring, ENNReal.rpow_add α α hx0 hxtop]

private lemma tsum_offDiag_mul_rpow {G : Type*} [DecidableEq G] (p : PMF G)
    {α : ℝ} (hα : 0 < α) (isDiag : Sym G 2 → Prop) [DecidablePred isDiag]
    (hisDiag : ∀ u, isDiag u ↔ ∃ x : G, u = x ::ₛ x ::ₛ Sym.nil) :
    (2 : ℝ≥0∞) ^ (α - 1) * (∑' z : G × G, if z.1 ≠ z.2 then p z.1 ^ α * p z.2 ^ α else 0) =
      ∑' u : Sym G 2, if ¬ isDiag u then multisetLaw p 2 u ^ α else 0 := by
  classical
  have h2pow : (2 : ℝ≥0∞) ^ α = 2 * (2 : ℝ≥0∞) ^ (α - 1) := by
    conv_lhs => rw [show α = 1 + (α - 1) by ring,
      ENNReal.rpow_add 1 (α - 1) two_ne_zero ENNReal.ofNat_ne_top, ENNReal.rpow_one]
  let pairSym : G × G → Sym G 2 := fun z ↦ z.1 ::ₛ z.2 ::ₛ Sym.nil
  rw [← ENNReal.tsum_mul_left]
  have hrew : (∑' z : G × G, (2 : ℝ≥0∞) ^ (α - 1) *
        if z.1 ≠ z.2 then p z.1 ^ α * p z.2 ^ α else 0) =
      ∑' u : Sym G 2, ∑' z : G × G,
        if z.1 ≠ z.2 ∧ pairSym z = u then
          (2 : ℝ≥0∞) ^ (α - 1) * (p z.1 ^ α * p z.2 ^ α) else 0 := by
    rw [tsum_comm]; refine tsum_congr fun z ↦ ?_
    by_cases hz : z.1 ≠ z.2
    · rw [ite_eq_left hz]
      exact ((tsum_eq_single (pairSym z) fun u hu ↦ ite_eq_right fun h ↦ hu h.2.symm).trans
        (ite_eq_left ⟨hz, rfl⟩)).symm
    · rw [ite_eq_right hz, mul_zero]
      exact (tsum_eq_zero_iff.mpr fun u ↦ ite_eq_right fun h ↦ hz h.1).symm
  rw [hrew]; refine tsum_congr fun u ↦ ?_
  by_cases hu : isDiag u
  · rw [ite_eq_right (not_not.mpr hu)]
    refine tsum_eq_zero_iff.mpr fun z ↦ ite_eq_right fun ⟨hz, hzu⟩ ↦ ?_
    rcases (hisDiag u).mp hu with ⟨x, rfl⟩
    have hz1 : z.1 = x := by
      have hm : z.1 ∈ x ::ₛ x ::ₛ Sym.nil := by rw [← hzu]; exact Sym.mem_cons_self z.1 _
      simpa [Sym.mem_cons, Sym.notMem_nil] using hm
    have hz2 : z.2 = x := by
      have hm : z.2 ∈ x ::ₛ x ::ₛ Sym.nil := by
        rw [← hzu]; exact Sym.mem_cons_of_mem (Sym.mem_cons_self z.2 _)
      simpa [Sym.mem_cons, Sym.notMem_nil] using hm
    exact False.elim (hz (hz1.trans hz2.symm))
  · rw [ite_eq_left hu]
    have hu' : ¬ (∃ x : G, u = x ::ₛ x ::ₛ Sym.nil) := fun h ↦ hu ((hisDiag u).mpr h)
    obtain ⟨x, s₁, rfl⟩ := Sym.exists_eq_cons_of_succ u
    obtain ⟨y, t₁, rfl⟩ := Sym.exists_eq_cons_of_succ s₁
    rw [Sym.eq_nil_of_card_zero t₁] at hu' ⊢
    have hxy : x ≠ y := fun h ↦ hu' ⟨x, h ▸ rfl⟩
    let s : Finset (G × G) := {(x, y), (y, x)}
    have hsum2 : (∑' z : G × G, if z.1 ≠ z.2 ∧ pairSym z = x ::ₛ y ::ₛ Sym.nil then
        (2 : ℝ≥0∞) ^ (α - 1) * (p z.1 ^ α * p z.2 ^ α) else 0) =
        2 * ((2 : ℝ≥0∞) ^ (α - 1) * (p x ^ α * p y ^ α)) := by
      have hts : (∑' z : G × G, if z.1 ≠ z.2 ∧ pairSym z = x ::ₛ y ::ₛ Sym.nil then
          (2 : ℝ≥0∞) ^ (α - 1) * (p z.1 ^ α * p z.2 ^ α) else 0) =
          ∑ z ∈ s, (2 : ℝ≥0∞) ^ (α - 1) * (p x ^ α * p y ^ α) := by
        refine (tsum_eq_sum fun z hz ↦ ite_eq_right fun h ↦ hz ?_).trans
          (Finset.sum_congr rfl fun z hz ↦ ?_)
        · rcases sym_two_eq_cases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [s, Prod.ext_iff, h1, h2]
        · rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · rw [ite_eq_left ⟨hxy, rfl⟩]
          · have hswap_pair : y ≠ x ∧ pairSym (y, x) = x ::ₛ y ::ₛ Sym.nil :=
              ⟨hxy.symm, Sym.cons_swap y x Sym.nil⟩
            rw [ite_eq_left hswap_pair, mul_comm (p y ^ α) (p x ^ α)]
      rw [hts, Finset.sum_pair (fun h ↦ hxy (Prod.mk.inj h).1), two_mul]
    rw [hsum2, ← mul_assoc, ← h2pow, multisetLaw_apply, tupleMultiplicity_two_ne hxy,
      Nat.cast_ofNat, Sym.coe_cons, Sym.coe_cons, Sym.coe_nil, Multiset.map_cons,
      Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_cons,
      Multiset.prod_zero, mul_one, ENNReal.mul_rpow_of_nonneg _ _ hα.le,
      ENNReal.mul_rpow_of_nonneg _ _ hα.le]

/-- Exact second-order multiset moment identity: for every $\alpha > 0$,
$M_\alpha(U_2) + 2^{\alpha - 1} P_{2\alpha} = 2^{\alpha - 1} P_\alpha^2 + P_{2\alpha}$. -/
theorem renyiMoment_multisetLaw_two_eq {G : Type*} (p : PMF G) {α : ℝ} (hα : 0 < α) :
    renyiMoment α (multisetLaw p 2) + (2 : ℝ≥0∞) ^ (α - 1) * powerSum (2 * α) p =
      (2 : ℝ≥0∞) ^ (α - 1) * powerSum α p ^ 2 + powerSum (2 * α) p := by
  classical
  let isDiag : Sym G 2 → Prop := fun u ↦ ∃ x : G, u = x ::ₛ x ::ₛ Sym.nil
  have hdiag_inj : Function.Injective (fun x : G ↦ x ::ₛ x ::ₛ Sym.nil) := fun x y hxy ↦ by
    dsimp only at hxy
    have hx : x ∈ y ::ₛ y ::ₛ Sym.nil := by rw [← hxy]; exact Sym.mem_cons_self x _
    simpa [Sym.mem_cons, Sym.notMem_nil] using hx
  have hdiag_sum : (∑' u : Sym G 2, if isDiag u then multisetLaw p 2 u ^ α else 0) =
      powerSum (2 * α) p := by
    have hpt : ∀ u : Sym G 2, (if isDiag u then multisetLaw p 2 u ^ α else 0) =
        ∑' x : G, if u = x ::ₛ x ::ₛ Sym.nil then p x ^ (2 * α) else 0 := fun u ↦ by
      by_cases hu : isDiag u
      · rcases hu with ⟨x, rfl⟩; rw [ite_eq_left ⟨x, rfl⟩]
        have hx_single : (∑' y : G, if x ::ₛ x ::ₛ Sym.nil = y ::ₛ y ::ₛ Sym.nil
            then p y ^ (2 * α) else 0) = p x ^ (2 * α) := by
          have hcongr : (fun y : G ↦ if x ::ₛ x ::ₛ Sym.nil = y ::ₛ y ::ₛ Sym.nil
              then p y ^ (2 * α) else 0) =
              (fun y : G ↦ if y = x then p y ^ (2 * α) else 0) :=
            funext fun y ↦ by
              by_cases hy : y = x <;> [simp [hy]; simp [hy, hdiag_inj.ne (Ne.symm hy)]]
          rw [hcongr]; exact ennreal_tsum_ite_eq x (fun y ↦ p y ^ (2 * α)) _
        rw [hx_single, multisetLaw_apply, tupleMultiplicity_two_diag x, Nat.cast_one, one_mul,
          Sym.coe_cons, Sym.coe_cons, Sym.coe_nil, Multiset.map_cons, Multiset.map_cons,
          Multiset.map_zero, Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_zero, mul_one,
          ENNReal.mul_rpow_of_nonneg _ _ hα.le, rpow_two_mul_eq hα]
      · rw [ite_eq_right hu]
        exact (tsum_eq_zero_iff.mpr fun x ↦ ite_eq_right fun h ↦ hu ⟨x, h⟩).symm
    rw [tsum_congr hpt, ennreal_tsum_comm, powerSum_def]
    exact tsum_congr fun x ↦
      (tsum_eq_single (x ::ₛ x ::ₛ Sym.nil) fun u hu ↦ ite_eq_right hu).trans (ite_eq_left rfl)
  have hmlaw_split : renyiMoment α (multisetLaw p 2) = powerSum (2 * α) p +
      ∑' u : Sym G 2, if ¬ isDiag u then multisetLaw p 2 u ^ α else 0 := by
    rw [renyiMoment_def, ← hdiag_sum, ← ennreal_tsum_add]
    exact tsum_congr fun u ↦ by by_cases hu : isDiag u <;> simp [hu]
  have hp2_split : powerSum α p ^ 2 =
      powerSum (2 * α) p + ∑' z : G × G, if z.1 ≠ z.2 then p z.1 ^ α * p z.2 ^ α else 0 := by
    have hsq : powerSum α p ^ 2 = ∑' z : G × G, p z.1 ^ α * p z.2 ^ α := by
      rw [powerSum_def, sq, ennreal_tsum_mul_tsum]
    have hdiag_prod : (∑' z : G × G, if z.1 = z.2 then p z.1 ^ α * p z.2 ^ α else 0) =
        powerSum (2 * α) p := by
      rw [powerSum_def, ennreal_tsum_prod']; refine tsum_congr fun x ↦ ?_
      refine (tsum_eq_single x fun y hy ↦ ite_eq_right (Ne.symm hy)).trans ?_
      rw [ite_eq_left rfl, ← rpow_two_mul_eq hα]
    rw [hsq, ← hdiag_prod, ← ennreal_tsum_add]
    exact tsum_congr fun z ↦ by by_cases hz : z.1 = z.2 <;> simp [hz]
  rw [hmlaw_split, hp2_split, mul_add, tsum_offDiag_mul_rpow p hα isDiag fun _ ↦ Iff.rfl,
    show (2 : ℝ≥0∞) ^ (α - 1) * powerSum (2 * α) p = powerSum (2 * α) p * (2 : ℝ≥0∞) ^ (α - 1)
      from mul_comm _ _]
  ring

theorem realRenyiMoment_multisetLaw_two_eq {G : Type*} (p : PMF G) {α : ℝ}
    (hα : 0 < α) (hfin : powerSum α p ≠ ⊤) :
    realRenyiMoment α (multisetLaw p 2) =
      (2 : ℝ) ^ (α - 1) * realPowerSum α p ^ 2 +
        (1 - (2 : ℝ) ^ (α - 1)) * realPowerSum (2 * α) p := by
  have hP2a_le : powerSum (2 * α) p ≤ powerSum α p ^ 2 := by
    rw [powerSum_def, powerSum_def, sq, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x ↦ ?_
    rw [rpow_two_mul_eq hα, ← ENNReal.tsum_mul_right]
    exact le_tsum (fun y : G ↦ p y ^ α * p x ^ α) x
  have hP2a_top : powerSum (2 * α) p ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.pow_ne_top hfin) hP2a_le
  have hM_top : renyiMoment α (multisetLaw p 2) ≠ ⊤ := by
    rcases lt_trichotomy α 1 with hlt | rfl | hgt
    · exact ne_top_of_le_ne_top (ENNReal.pow_ne_top hfin)
        (renyiMoment_multisetLaw_le_of_lt_one p 2 hα hlt)
    · rw [renyiMoment_def]; simp only [ENNReal.rpow_one, (multisetLaw p 2).tsum_coe]
      exact ENNReal.one_ne_top
    · exact ne_top_of_le_ne_top
        (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hgt.le)
          (ENNReal.natCast_ne_top _)) (ENNReal.pow_ne_top hfin))
        (renyiMoment_multisetLaw_le_of_one_lt p 2 hgt)
  have h2top : (2 : ℝ≥0∞) ^ (α - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg' zero_lt_two ENNReal.ofNat_ne_top
  have h2real : ((2 : ℝ≥0∞) ^ (α - 1)).toReal = (2 : ℝ) ^ (α - 1) := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
    rw [h2, ENNReal.ofReal_rpow_of_pos zero_lt_two,
      ENNReal.toReal_ofReal (Real.rpow_nonneg zero_le_two _)]
  have htoReal := congrArg ENNReal.toReal (renyiMoment_multisetLaw_two_eq p hα)
  rw [ENNReal.toReal_add hM_top (ENNReal.mul_ne_top h2top hP2a_top),
    ENNReal.toReal_add (ENNReal.mul_ne_top h2top (ENNReal.pow_ne_top hfin)) hP2a_top,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, h2real] at htoReal
  rw [realRenyiMoment_def, realPowerSum_def, realPowerSum_def]; linarith

private lemma renyiEntropy_ne_top_of_wellDefined {G : Type*} {h : ℕ} {α : ℝ}
    (hα : 0 < α) (p : PMF G) (hwd : RenyiDeficitWellDefined α h p) :
    renyiEntropy α (multisetLaw p h) ≠ ⊤ := by
  rw [renyiDeficitWellDefined_def] at hwd
  by_cases hα1 : α = 1
  · subst hα1; have hwd' : InformationTheory.pmfShannonEntropy p ≠ ⊤ := by simpa using hwd
    rw [renyiEntropy_one]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top h) hwd')
      (pmfShannonEntropy_multisetLaw_le_mul p h)
  · rw [ite_eq_right hα1] at hwd
    rw [(renyiEntropy_eq_ofReal_of_ne_one (multisetLaw p h) hα hα1 hwd).1]
    exact ENNReal.ofReal_ne_top

theorem renyiDeficit_nonneg {G Z : Type*} {h : ℕ} {α : ℝ} (hα : 0 < α)
    (π : Sym G h → Z) (p : PMF G) (hwd : RenyiDeficitWellDefined α h p) :
    0 ≤ renyiDeficit α π p := by
  rw [renyiDeficit_def, sub_nonneg]
  exact ENNReal.toReal_mono (renyiEntropy_ne_top_of_wellDefined hα p hwd)
    (pmfRenyiEntropy_map_le (ENNReal.ofReal α) (multisetLaw p h) π)

private lemma injOn_of_renyiMoment_map_eq {X Y : Type*} (q : PMF X) (π : X → Y)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hfin : renyiMoment α q ≠ ⊤)
    (heq : renyiMoment α (q.map π) = renyiMoment α q) : Set.InjOn π q.support := by
  classical
  intro x₁ hx₁ x₂ hx₂ hπ; by_contra hne
  let f : Y → X → ℝ≥0∞ := fun y x ↦ if y = π x then q x else 0
  have hfx₁ : 0 < f (π x₁) x₁ := by simpa [f] using (q.apply_pos_iff x₁).mpr hx₁
  have hfx₂ : 0 < f (π x₁) x₂ := by simpa [f, hπ] using (q.apply_pos_iff x₂).mpr hx₂
  have hfib_sum : (∑' y : Y, ∑' x : X, f y x ^ α) = renyiMoment α q := tsum_fiber_rpow_eq q π hα0
  have hmap_sum : (∑' y : Y, (∑' x : X, f y x) ^ α) = renyiMoment α (q.map π) := by
    rw [renyiMoment_def]; exact tsum_congr fun y ↦ by rw [PMF.map_apply]
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have hfin_y : (∑' x, f (π x₁) x ^ α) ≠ ⊤ :=
      ne_top_of_le_ne_top (hfib_sum ▸ hfin) (le_tsum (fun y ↦ ∑' x, f y x ^ α) (π x₁))
    have hle_all : ∀ y : Y, (∑' x, f y x) ^ α ≤ ∑' x, f y x ^ α :=
      fun y ↦ rpow_tsum_le_tsum_rpow (f y) hα0 hlt.le
    have hfin_lhs : (∑' y : Y, (∑' x, f y x) ^ α) ≠ ⊤ :=
      ne_top_of_le_ne_top (hfib_sum ▸ hfin) (ennreal_tsum_le_tsum hle_all)
    have hsum_lt : (∑' y : Y, (∑' x, f y x) ^ α) < ∑' y : Y, ∑' x, f y x ^ α :=
      ennreal_tsum_lt_tsum (π x₁) hfin_lhs hle_all
        (rpow_tsum_lt_tsum_rpow_of_two_pos (f (π x₁)) hα0 hlt hfin_y hne hfx₁ hfx₂)
    rw [hmap_sum, hfib_sum, heq] at hsum_lt; exact lt_irrefl _ hsum_lt
  · have hfin_y : (∑' x, f (π x₁) x) ≠ ⊤ := by
      rw [← PMF.map_apply]; exact (q.map π).apply_ne_top (π x₁)
    have hfin_rhs : (∑' y : Y, (∑' x, f y x) ^ α) ≠ ⊤ := by
      have hle1 : (∑' y : Y, (∑' x, f y x) ^ α) ≤ 1 := by
        refine (ennreal_tsum_le_tsum fun y ↦ ?_).trans_eq (q.map π).tsum_coe
        rw [← PMF.map_apply]
        simpa using ENNReal.rpow_le_rpow_of_exponent_ge ((q.map π).coe_le_one y) hgt.le
      exact (hle1.trans_lt ENNReal.one_lt_top).ne
    have hle_all : ∀ y : Y, ∑' x, f y x ^ α ≤ (∑' x, f y x) ^ α :=
      fun y ↦ tsum_rpow_le_rpow_tsum (f y) hgt.le
    have hfin_lhs : (∑' y : Y, ∑' x, f y x ^ α) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin_rhs (ennreal_tsum_le_tsum hle_all)
    have hsum_lt : (∑' y : Y, ∑' x, f y x ^ α) < ∑' y : Y, (∑' x, f y x) ^ α :=
      ennreal_tsum_lt_tsum (π x₁) hfin_lhs hle_all
        (tsum_rpow_lt_rpow_tsum_of_two_pos (f (π x₁)) hgt hfin_y hne hfx₁ hfx₂)
    rw [hfib_sum, hmap_sum, heq] at hsum_lt; exact lt_irrefl _ hsum_lt

private lemma injOn_of_shannon_map_eq {X Y : Type*} (q : PMF X) (π : X → Y)
    (hfin : InformationTheory.pmfShannonEntropy q ≠ ⊤)
    (heq : InformationTheory.pmfShannonEntropy (q.map π) =
      InformationTheory.pmfShannonEntropy q) : Set.InjOn π q.support := by
  have hchain := pmfShannonEntropy_eq_add_cond q π; rw [heq] at hchain
  have hzero : (∑' x : X, ENNReal.ofReal
      ((q x).toReal * Real.log (((q.map π) (π x)).toReal / (q x).toReal))) = 0 := by
    have h0 : InformationTheory.pmfShannonEntropy q + 0 = InformationTheory.pmfShannonEntropy q +
        ∑' x : X, ENNReal.ofReal
          ((q x).toReal * Real.log (((q.map π) (π x)).toReal / (q x).toReal)) := by
      rw [add_zero]; exact hchain
    exact (WithTop.add_left_cancel hfin h0).symm
  rw [tsum_eq_zero_iff] at hzero
  intro x₁ hx₁ x₂ hx₂ hπ; by_contra hne
  have hle0 : (q x₁).toReal * Real.log (((q.map π) (π x₁)).toReal / (q x₁).toReal) = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp (hzero x₁)) (condEntropyTerm_nonneg q π x₁)
  have hqx₁_pos : 0 < (q x₁).toReal :=
    ENNReal.toReal_pos ((q.mem_support_iff x₁).mp hx₁) (q.apply_ne_top x₁)
  have hlog0 : Real.log (((q.map π) (π x₁)).toReal / (q x₁).toReal) = 0 :=
    (mul_eq_zero.mp hle0).resolve_left hqx₁_pos.ne'
  have hratio_pos : 0 < ((q.map π) (π x₁)).toReal / (q x₁).toReal :=
    div_pos (hqx₁_pos.trans_le (ENNReal.toReal_mono ((q.map π).apply_ne_top (π x₁))
      (apply_le_map_apply q π x₁))) hqx₁_pos
  have hratio1 : ((q.map π) (π x₁)).toReal / (q x₁).toReal = 1 := by
    rcases Real.log_eq_zero.mp hlog0 with h | h | h
    · exact False.elim (hratio_pos.ne' h)
    · exact h
    · linarith
  have hmap_eq : (q.map π) (π x₁) = q x₁ :=
    (ENNReal.toReal_eq_toReal_iff' ((q.map π).apply_ne_top (π x₁)) (q.apply_ne_top x₁)).mp
      ((div_eq_one_iff_eq hqx₁_pos.ne').mp hratio1)
  have hpair_le : q x₁ + q x₂ ≤ (q.map π) (π x₁) := by
    classical
    rw [PMF.map_apply]
    have hsum2 : (∑ x ∈ ({x₁, x₂} : Finset X), if π x₁ = π x then q x else 0) = q x₁ + q x₂ := by
      rw [Finset.sum_pair hne, ite_eq_left rfl, ite_eq_left hπ]
    exact hsum2 ▸ sum_le_tsum ({x₁, x₂} : Finset X)
  rw [hmap_eq] at hpair_le
  exact ((ENNReal.lt_add_right (q.apply_ne_top x₁) ((q.apply_pos_iff x₂).mpr hx₂).ne').trans_le
    hpair_le).false

theorem renyiDeficit_eq_zero_iff {G Z : Type*} {h : ℕ} {α : ℝ} (hα : 0 < α)
    (π : Sym G h → Z) (p : PMF G) (hwd : RenyiDeficitWellDefined α h p) :
    renyiDeficit α π p = 0 ↔ Set.InjOn π (multisetLaw p h).support := by
  have htop_U : renyiEntropy α (multisetLaw p h) ≠ ⊤ :=
    renyiEntropy_ne_top_of_wellDefined hα p hwd
  have htop_map : renyiEntropy α ((multisetLaw p h).map π) ≠ ⊤ :=
    ne_top_of_le_ne_top htop_U (pmfRenyiEntropy_map_le (ENNReal.ofReal α) (multisetLaw p h) π)
  refine ⟨fun hzero ↦ ?_, fun hinj ↦ ?_⟩
  · have hent_eq :
        renyiEntropy α ((multisetLaw p h).map π) = renyiEntropy α (multisetLaw p h) :=
      (ENNReal.toReal_eq_toReal_iff' htop_map htop_U).mp
        (by rw [renyiDeficit_def] at hzero; linarith)
    by_cases hα1 : α = 1
    · subst hα1; rw [renyiEntropy_one, renyiEntropy_one] at hent_eq
      exact injOn_of_shannon_map_eq (multisetLaw p h) π
        (by simpa [renyiEntropy_one] using htop_U) hent_eq
    · rw [renyiDeficitWellDefined_def, ite_eq_right hα1] at hwd
      have hmom_map_top : renyiMoment α ((multisetLaw p h).map π) ≠ ⊤ := by
        rcases lt_or_gt_of_ne hα1 with hlt | hgt
        · exact ne_top_of_le_ne_top hwd (renyiMoment_map_le_of_lt_one (multisetLaw p h) π hα hlt)
        · exact ((renyiMoment_le_one_of_one_lt ((multisetLaw p h).map π) hgt).trans_lt
            ENNReal.one_lt_top).ne
      obtain ⟨hE1, hnn1⟩ :=
        renyiEntropy_eq_ofReal_of_ne_one ((multisetLaw p h).map π) hα hα1 hmom_map_top
      obtain ⟨hE2, hnn2⟩ := renyiEntropy_eq_ofReal_of_ne_one (multisetLaw p h) hα hα1 hwd
      rw [hE1, hE2, ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2] at hent_eq
      have hlog_eq := mul_left_cancel₀ (inv_ne_zero (sub_ne_zero.mpr (Ne.symm hα1))) hent_eq
      have hreal_eq := Real.log_injOn_pos
        (ENNReal.toReal_pos (renyiMoment_pos ((multisetLaw p h).map π)).ne' hmom_map_top)
        (ENNReal.toReal_pos (renyiMoment_pos (multisetLaw p h)).ne' hwd) hlog_eq
      exact injOn_of_renyiMoment_map_eq (multisetLaw p h) π hα hα1 hwd
        ((ENNReal.toReal_eq_toReal_iff' hmom_map_top hwd).mp hreal_eq)
  · rw [renyiDeficit_def, renyiEntropy_def, renyiEntropy_def,
      pmfRenyiEntropy_map_of_injOn (multisetLaw p h) hinj, sub_self]

theorem renyiDeficit_comp {G Z W : Type*} {h : ℕ} {α : ℝ} (hα : 0 < α)
    (π : Sym G h → Z) (ψ : Z → W) (p : PMF G) (hwd : RenyiDeficitWellDefined α h p) :
    renyiDeficit α π p ≤ renyiDeficit α (ψ ∘ π) p := by
  rw [renyiDeficit_def, renyiDeficit_def, ← PMF.map_comp]
  have hle : renyiEntropy α (((multisetLaw p h).map π).map ψ) ≤
      renyiEntropy α ((multisetLaw p h).map π) :=
    pmfRenyiEntropy_map_le (ENNReal.ofReal α) ((multisetLaw p h).map π) ψ
  have htop : renyiEntropy α ((multisetLaw p h).map π) ≠ ⊤ :=
    ne_top_of_le_ne_top (renyiEntropy_ne_top_of_wellDefined hα p hwd)
      (pmfRenyiEntropy_map_le (ENNReal.ofReal α) (multisetLaw p h) π)
  exact sub_le_sub_left (ENNReal.toReal_mono htop hle) _

theorem renyiMoment_eq_mul_exp_renyiDeficit {G Z : Type*} {h : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (π : Sym G h → Z) (p : PMF G)
    (hwd : RenyiDeficitWellDefined α h p) :
    renyiMoment α (multisetLaw p h) =
      renyiMoment α ((multisetLaw p h).map π) *
        ENNReal.ofReal (Real.exp ((1 - α) * renyiDeficit α π p)) := by
  rw [renyiDeficitWellDefined_def, ite_eq_right hα1] at hwd
  have hmom_map_top : renyiMoment α ((multisetLaw p h).map π) ≠ ⊤ := by
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · exact ne_top_of_le_ne_top hwd (renyiMoment_map_le_of_lt_one (multisetLaw p h) π hα0 hlt)
    · exact ((renyiMoment_le_one_of_one_lt ((multisetLaw p h).map π) hgt).trans_lt
        ENNReal.one_lt_top).ne
  obtain ⟨hEU, hnnU⟩ := renyiEntropy_eq_ofReal_of_ne_one (multisetLaw p h) hα0 hα1 hwd
  obtain ⟨hEm, hnnm⟩ :=
    renyiEntropy_eq_ofReal_of_ne_one ((multisetLaw p h).map π) hα0 hα1 hmom_map_top
  have hrpos_U : 0 < (renyiMoment α (multisetLaw p h)).toReal :=
    ENNReal.toReal_pos (renyiMoment_pos (multisetLaw p h)).ne' hwd
  have hrpos_m : 0 < (renyiMoment α ((multisetLaw p h).map π)).toReal :=
    ENNReal.toReal_pos (renyiMoment_pos ((multisetLaw p h).map π)).ne' hmom_map_top
  have hexp : Real.exp ((1 - α) * renyiDeficit α π p) =
      (renyiMoment α (multisetLaw p h)).toReal /
        (renyiMoment α ((multisetLaw p h).map π)).toReal := by
    rw [renyiDeficit_def, hEU, hEm, ENNReal.toReal_ofReal hnnU, ENNReal.toReal_ofReal hnnm,
      ← mul_sub, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm hα1)), one_mul,
      ← Real.log_div hrpos_U.ne' hrpos_m.ne', Real.exp_log (div_pos hrpos_U hrpos_m)]
  calc renyiMoment α (multisetLaw p h)
      = ENNReal.ofReal (renyiMoment α (multisetLaw p h)).toReal := (ENNReal.ofReal_toReal hwd).symm
    _ = ENNReal.ofReal ((renyiMoment α ((multisetLaw p h).map π)).toReal *
          Real.exp ((1 - α) * renyiDeficit α π p)) := by
        rw [hexp, mul_div_cancel₀ _ hrpos_m.ne']
    _ = renyiMoment α ((multisetLaw p h).map π) *
          ENNReal.ofReal (Real.exp ((1 - α) * renyiDeficit α π p)) := by
        rw [ENNReal.ofReal_mul hrpos_m.le, ENNReal.ofReal_toReal hmom_map_top]

private lemma prod_map_pairSym {G : Type*} (p : PMF G) :
    (p.prod p).map (fun z : G × G ↦ z.1 ::ₛ z.2 ::ₛ Sym.nil) = multisetLaw p 2 := by
  rw [multisetLaw_def, iidTuplePMF_succ, iidTuplePMF_succ, iidTuplePMF_zero]
  have hp1 : (p.prod (PMF.pure Fin.elim0)).map (fun x : G × (Fin 0 → G) ↦ Fin.cons x.1 x.2) =
      p.map (fun x : G ↦ @Fin.cons 0 (fun _ ↦ G) x Fin.elim0) := by
    ext a
    classical
    simp only [PMF.map_apply, PMF.prod_apply, PMF.pure_apply]; rw [ennreal_tsum_prod']
    refine tsum_congr fun x ↦ ?_
    exact (tsum_eq_single Fin.elim0 fun z hz ↦ by simp [ite_eq_right hz]).trans (by simp)
  have hp_prod : p.prod (p.map fun x : G ↦ @Fin.cons 0 (fun _ ↦ G) x Fin.elim0) =
      (p.prod p).map (Prod.map id fun x : G ↦ @Fin.cons 0 (fun _ ↦ G) x Fin.elim0) := by
    have h := prod_map_prod p p id fun x : G ↦ @Fin.cons 0 (fun _ ↦ G) x Fin.elim0
    rwa [PMF.map_id] at h
  rw [hp1, hp_prod, PMF.map_comp, PMF.map_comp]
  congr 1

theorem shannonDeficit_two_eq_doubling {G : Type*} [AddCommMonoid G] (p : PMF G)
    (hp : InformationTheory.pmfShannonEntropy p ≠ ⊤) :
    renyiDeficit 1 (symSum 2) p =
      (InformationTheory.pmfShannonEntropy p).toReal -
        Real.log 2 * (1 - realPowerSum 2 p) -
        ((InformationTheory.pmfShannonEntropy (sumLaw p 2)).toReal -
          (InformationTheory.pmfShannonEntropy p).toReal) := by
  classical
  let π₂ : G × G → Sym G 2 := fun z ↦ z.1 ::ₛ z.2 ::ₛ Sym.nil
  have hchain := pmfShannonEntropy_eq_add_cond (p.prod p) π₂
  rw [prod_map_pairSym p, ← InformationTheory.pmfRenyiEntropy_one,
    InformationTheory.pmfRenyiEntropy_prod 1 p p, InformationTheory.pmfRenyiEntropy_one,
    ← two_mul] at hchain
  have hP2_le1 : powerSum 2 p ≤ 1 := by
    rw [powerSum_def]
    exact (ennreal_tsum_le_tsum fun x ↦
      (ENNReal.rpow_le_rpow_of_exponent_ge (p.coe_le_one x) (by norm_num : (1 : ℝ) ≤ 2)).trans_eq
        (ENNReal.rpow_one (p x))).trans_eq p.tsum_coe
  have hP2_top : powerSum 2 p ≠ ⊤ := (hP2_le1.trans_lt ENNReal.one_lt_top).ne
  have hP2_real_le1 : realPowerSum 2 p ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top hP2_le1
  have hcond : (∑' z : G × G, ENNReal.ofReal (((p.prod p) z).toReal *
      Real.log (((multisetLaw p 2) (π₂ z)).toReal / ((p.prod p) z).toReal))) =
      ENNReal.ofReal (Real.log 2 * (1 - realPowerSum 2 p)) := by
    have hpt : ∀ z : G × G,
        ENNReal.ofReal (((p.prod p) z).toReal *
          Real.log (((multisetLaw p 2) (π₂ z)).toReal / ((p.prod p) z).toReal)) =
        ENNReal.ofReal (Real.log 2) * (if z.1 ≠ z.2 then p z.1 * p z.2 else 0) := by
      rintro ⟨x, y⟩; rw [PMF.prod_apply]
      by_cases hxy : x = y
      · subst hxy
        have hml : multisetLaw p 2 (π₂ (x, x)) = p x * p x := by
          simp [π₂, multisetLaw_apply, Sym.coe_cons, Sym.coe_nil]
        rw [hml]; rcases eq_or_ne (p x * p x).toReal 0 with h0 | h0 <;> simp [h0]
      · have hml : multisetLaw p 2 (π₂ (x, y)) = 2 * (p x * p y) := by
          simp [π₂, multisetLaw_apply, tupleMultiplicity_two_ne hxy, Sym.coe_cons, Sym.coe_nil]
        rw [hml, ite_eq_left hxy]
        rcases eq_or_ne (p x * p y).toReal 0 with h0 | h0
        · have h0' : p x * p y = 0 := (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right
            (ENNReal.mul_ne_top (p.apply_ne_top x) (p.apply_ne_top y))
          simp [h0']
        · have h2r : (2 * (p x * p y)).toReal = 2 * (p x * p y).toReal := by
            rw [ENNReal.toReal_mul]; simp
          rw [h2r, mul_div_cancel_right₀ _ h0, mul_comm _ (Real.log 2),
            ENNReal.ofReal_mul (Real.log_nonneg (by norm_num)),
            ENNReal.ofReal_toReal (ENNReal.mul_ne_top (p.apply_ne_top x) (p.apply_ne_top y))]
    rw [tsum_congr hpt, ENNReal.tsum_mul_left]
    have hsum_ne : (∑' z : G × G, if z.1 ≠ z.2 then p z.1 * p z.2 else 0) =
        ENNReal.ofReal (1 - realPowerSum 2 p) := by
      have h1 : (1 : ℝ≥0∞) =
          powerSum 2 p + ∑' z : G × G, if z.1 ≠ z.2 then p z.1 * p z.2 else 0 := by
        have hprod1 : (1 : ℝ≥0∞) = ∑' z : G × G, p z.1 * p z.2 := by
          rw [← p.tsum_coe, ← mul_one (∑' x, p x)]; conv_lhs => rw [← p.tsum_coe]
          exact ennreal_tsum_mul_tsum p p
        have hdiag1 : powerSum 2 p = ∑' z : G × G, if z.1 = z.2 then p z.1 * p z.2 else 0 := by
          rw [powerSum_def, ennreal_tsum_prod']; refine tsum_congr fun x ↦ ?_
          symm; refine (tsum_eq_single x fun y hy ↦ ite_eq_right (Ne.symm hy)).trans ?_
          rw [ite_eq_left rfl, ← sq, ENNReal.rpow_two]
        rw [hprod1, hdiag1, ← ennreal_tsum_add]
        exact tsum_congr fun z ↦ by by_cases hz : z.1 = z.2 <;> simp [hz]
      have hne_top : (∑' z : G × G, if z.1 ≠ z.2 then p z.1 * p z.2 else 0) ≠ ⊤ :=
        fun htop ↦ ENNReal.one_ne_top (by rw [h1, htop, add_top])
      have htoReal := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_one, ENNReal.toReal_add hP2_top hne_top] at htoReal
      rw [← ENNReal.ofReal_toReal hne_top, realPowerSum_def]; congr 1; linarith
    rw [hsum_ne, ← ENNReal.ofReal_mul (Real.log_nonneg (by norm_num))]
  rw [hcond] at hchain
  have hmlaw2_top : InformationTheory.pmfShannonEntropy (multisetLaw p 2) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top 2) hp)
      (pmfShannonEntropy_multisetLaw_le_mul p 2)
  have htoReal := congrArg ENNReal.toReal hchain
  rw [ENNReal.toReal_mul, show (2 : ℝ≥0∞).toReal = 2 by norm_num,
    ENNReal.toReal_add hmlaw2_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal
      (mul_nonneg (Real.log_nonneg (by norm_num)) (sub_nonneg.mpr hP2_real_le1))] at htoReal
  rw [renyiDeficit_def, renyiEntropy_one, renyiEntropy_one, ← sumLaw_def]; linarith

theorem listDeficit_eq_zero_iff {G Z : Type*} {h g : ℕ} (hg : 1 ≤ g) {α : ℝ}
    (hα : 0 < α) (f : Sym G h → Z) (p : PMF G) (hwd : RenyiDeficitWellDefined α h p) :
    listDeficit g α f p = 0 ↔ IsAdmissible f g p.support := by
  classical
  have hS_ne :
      { r : ℝ | ∃ χ : Sym G h → Fin g, r = renyiDeficit α (fun u ↦ (f u, χ u)) p }.Nonempty :=
    ⟨_, fun _ ↦ ⟨0, hg⟩, rfl⟩
  have hS_bdd :
      BddBelow { r : ℝ | ∃ χ : Sym G h → Fin g, r = renyiDeficit α (fun u ↦ (f u, χ u)) p } :=
    ⟨0, fun r ⟨_, hr⟩ ↦ hr ▸ renyiDeficit_nonneg hα _ p hwd⟩
  refine ⟨fun hzero ↦ ?_, fun hadm ↦ ?_⟩
  · by_contra hnot; rw [isAdmissible_iff] at hnot; push Not at hnot
    obtain ⟨z, F, hF, hFcard⟩ := hnot
    let π_pair : Sym G h → Sym G h → (Sym G h → Sym G h) :=
      fun u₁ u₂ u ↦ if u = u₂ then u₁ else u
    let pairs : Finset (Sym G h × Sym G h) := (F ×ˢ F).filter fun ab ↦ ab.1 ≠ ab.2
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
    have hpairs_ne : pairs.Nonempty :=
      ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩⟩
    have hpos_pair : ∀ ab ∈ pairs, 0 < renyiDeficit α (π_pair ab.1 ab.2) p := by
      intro ab hab'; rw [Finset.mem_filter, Finset.mem_product] at hab'
      refine lt_of_le_of_ne (renyiDeficit_nonneg hα (π_pair ab.1 ab.2) p hwd) fun h0 ↦ ?_
      have hinj := (renyiDeficit_eq_zero_iff hα (π_pair ab.1 ab.2) p hwd).mp h0.symm
      have h1supp := (mem_support_multisetLaw_iff p h ab.1).mpr (hF ab.1 hab'.1.1).1
      have h2supp := (mem_support_multisetLaw_iff p h ab.2).mpr (hF ab.2 hab'.1.2).1
      exact hab'.2 (hinj h1supp h2supp (by simp [π_pair]))
    let m : ℝ := pairs.inf' hpairs_ne fun ab ↦ renyiDeficit α (π_pair ab.1 ab.2) p
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hpairs_ne).mpr hpos_pair
    have hm_le : m ≤ listDeficit g α f p := by
      rw [listDeficit_def]; refine le_csInf hS_ne ?_; rintro r ⟨χ, rfl⟩
      have hcard_lt : (F.image χ).card < F.card :=
        ((Finset.card_le_card (Finset.subset_univ _)).trans_eq (Finset.card_fin g)).trans_lt hFcard
      obtain ⟨u₁, hu₁, u₂, hu₂, hu_ne, hχ_eq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt
          (fun u hu ↦ Finset.mem_image_of_mem χ hu)
      have hcomp : (fun u ↦ (f u, χ u)) = (fun u ↦ (f u, χ u)) ∘ π_pair u₁ u₂ := by
        funext u; by_cases hu : u = u₂
        · rw [hu]; simp only [Function.comp_apply, π_pair, ite_true]
          exact Prod.ext ((hF u₁ hu₁).2.trans (hF u₂ hu₂).2.symm).symm hχ_eq.symm
        · simp [π_pair, hu]
      have hle_comp := renyiDeficit_comp hα (π_pair u₁ u₂) (fun u ↦ (f u, χ u)) p hwd
      rw [← hcomp] at hle_comp
      have hpair_mem : (u₁, u₂) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu₁, hu₂⟩, hu_ne⟩
      have hinf_le : m ≤ renyiDeficit α (π_pair u₁ u₂) p :=
        Finset.inf'_le (f := fun ab : Sym G h × Sym G h ↦ renyiDeficit α (π_pair ab.1 ab.2) p)
          hpair_mem
      exact hinf_le.trans hle_comp
    linarith
  · have hfib_fin : ∀ z : Z, { u : Sym G h | (∀ a ∈ u, a ∈ p.support) ∧ f u = z }.Finite := by
      intro z; by_contra hinf
      obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (g + 1)
      have hle := hadm z F fun u hu ↦ hFsub hu; omega
    obtain ⟨fibFin, hfibFin⟩ : ∃ fibFin : Z → Finset (Sym G h),
        ∀ z u, u ∈ fibFin z ↔ (∀ a ∈ u, a ∈ p.support) ∧ f u = z :=
      ⟨fun z ↦ (hfib_fin z).toFinset, fun z u ↦ (hfib_fin z).mem_toFinset⟩
    have hfib_card : ∀ z : Z, (fibFin z).card ≤ g := fun z ↦
      hadm z (fibFin z) fun u hu ↦ (hfibFin z u).mp hu
    let χ : Sym G h → Fin g := fun u ↦
      if hu : u ∈ fibFin (f u)
      then Fin.castLE (hfib_card (f u)) ((fibFin (f u)).equivFin ⟨u, hu⟩) else ⟨0, hg⟩
    have hinj : Set.InjOn (fun u ↦ (f u, χ u)) (multisetLaw p h).support := by
      intro u₁ hu₁ u₂ hu₂ hpair
      have hf_eq : f u₁ = f u₂ := (Prod.mk.inj hpair).1
      have hχ_eq : χ u₁ = χ u₂ := (Prod.mk.inj hpair).2
      have hu₁' : u₁ ∈ fibFin (f u₁) :=
        (hfibFin (f u₁) u₁).mpr ⟨(mem_support_multisetLaw_iff p h u₁).mp hu₁, rfl⟩
      have hu₂' : u₂ ∈ fibFin (f u₁) :=
        (hfibFin (f u₁) u₂).mpr ⟨(mem_support_multisetLaw_iff p h u₂).mp hu₂, hf_eq.symm⟩
      have hχ1 :
          χ u₁ = Fin.castLE (hfib_card (f u₁)) ((fibFin (f u₁)).equivFin ⟨u₁, hu₁'⟩) :=
        dite_eq_left hu₁'
      have hχ2 :
          χ u₂ = Fin.castLE (hfib_card (f u₁)) ((fibFin (f u₁)).equivFin ⟨u₂, hu₂'⟩) := by
        dsimp only [χ]; rw [← hf_eq]; exact dite_eq_left hu₂'
      rw [hχ1, hχ2] at hχ_eq
      exact Subtype.mk.inj ((fibFin (f u₁)).equivFin.injective
        (Fin.castLE_injective (hfib_card (f u₁)) hχ_eq))
    exact le_antisymm
      (csInf_le hS_bdd
        ⟨χ, ((renyiDeficit_eq_zero_iff hα (fun u ↦ (f u, χ u)) p hwd).mpr hinj).symm⟩)
      (le_csInf hS_ne fun r ⟨_, hr⟩ ↦ hr ▸ renyiDeficit_nonneg hα _ p hwd)

theorem listSidonDeficit_eq_zero_iff {G : Type*} [AddCommMonoid G] {h g : ℕ}
    (hg : 1 ≤ g) {α : ℝ} (hα : 0 < α) (p : PMF G) (hwd : RenyiDeficitWellDefined α h p) :
    listSidonDeficit g α h p = 0 ↔ Set.IsAddSidonOfOrder p.support h g := by
  rw [listSidonDeficit_def, listDeficit_eq_zero_iff hg hα (symSum h) p hwd, isAdmissible_symSum_iff]

/-- Zero deletion cost when `p.support` is already an additive $B_h[g]$ set. -/
theorem sidonDeletionCost_eq_zero_of_isAddSidonOfOrder {G : Type*} [AddCommMonoid G]
    {g h : ℕ} {p : PMF G} (hsidon : Set.IsAddSidonOfOrder p.support h g) :
    sidonDeletionCost g h p = 0 := by
  rw [sidonDeletionCost_def, deletionCostOn_def]
  have h1 : (1 : ℝ) ∈ { r : ℝ | ∃ B ⊆ p.support, IsAdmissible (symSum h) g B ∧
      r = (p.toOuterMeasure B).toReal } :=
    ⟨p.support, Set.Subset.rfl, isAdmissible_symSum_iff.mpr hsidon,
      by rw [(p.toOuterMeasure_apply_eq_one_iff p.support).mpr Set.Subset.rfl, ENNReal.toReal_one]⟩
  have hsup1 : sSup { r : ℝ | ∃ B ⊆ p.support, IsAdmissible (symSum h) g B ∧
      r = (p.toOuterMeasure B).toReal } = 1 :=
    le_antisymm (csSup_le ⟨1, h1⟩ fun r ⟨B, _, _, hr⟩ ↦
      hr ▸ ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one p B))
      (le_csSup ⟨1, fun _ ⟨B, _, _, hr⟩ ↦
        hr ▸ ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one p B)⟩ h1)
  rw [hsup1, sub_self]

theorem extremalListStability_zero_eq {g : ℕ} (hg : 1 ≤ g) {α β D : ℝ}
    (hα : 0 < α) (_hβ : 0 < β) (_hD : 0 ≤ D) {h : ℕ} (_hh : 2 ≤ h) :
    extremalListStability g α β D h 0 = 0 := by
  rw [extremalListStability_def]
  set S := { r : ℝ | ∃ (G : Type) (_ : AddCommGroup G) (p : PMF G),
    RenyiDeficitWellDefined α h p ∧ listSidonDeficit g α h p ≤ 0 ∧
      renyiEntropy β p ≤ ENNReal.ofReal D ∧ r = sidonDeletionCost g h p }
  have h0_mem : (0 : ℝ) ∈ S := by
    let p₀ : PMF ℤ := PMF.pure 0
    have hwd₀ : RenyiDeficitWellDefined α h p₀ := by
      rw [renyiDeficitWellDefined_def]
      split_ifs with hα1
      · simp [p₀]
      · rw [multisetLaw_pure, renyiMoment_def]
        refine ne_of_eq_of_ne ((tsum_eq_single (Sym.replicate h (0 : ℤ)) fun u hu ↦ by
          simp [PMF.pure_apply, hu, ENNReal.zero_rpow_of_pos hα]).trans (by simp))
          ENNReal.one_ne_top
    have hsidon₀ : Set.IsAddSidonOfOrder p₀.support h g := by
      rw [PMF.support_pure]; exact Set.subsingleton_singleton.isAddSidonOfOrder hg
    exact ⟨ℤ, inferInstance, p₀, hwd₀,
      ((listSidonDeficit_eq_zero_iff hg hα p₀ hwd₀).mpr hsidon₀).le,
      by simp [p₀, renyiEntropy_def],
      (sidonDeletionCost_eq_zero_of_isAddSidonOfOrder hsidon₀).symm⟩
  refine le_antisymm (csSup_le ⟨0, h0_mem⟩ fun r ⟨G, _, p, hwd, hC, _, hr⟩ ↦ ?_)
    (le_csSup ⟨1, fun r ⟨_, _, p', _, _, _, hr⟩ ↦ hr ▸ deletionCostOn_le_one _ _ p'⟩ h0_mem)
  have hnn : 0 ≤ listSidonDeficit g α h p := by
    rw [listSidonDeficit_def, listDeficit_def]
    exact le_csInf ⟨_, fun _ ↦ ⟨0, hg⟩, rfl⟩ fun _ ⟨_, hr'⟩ ↦ hr' ▸ renyiDeficit_nonneg hα _ p hwd
  exact hr ▸ (sidonDeletionCost_eq_zero_of_isAddSidonOfOrder
    ((listSidonDeficit_eq_zero_iff hg hα p hwd).mp (le_antisymm hC hnn))).le

end SectionTwoPropositions

end Papers.arxiv_2609_23922
end
