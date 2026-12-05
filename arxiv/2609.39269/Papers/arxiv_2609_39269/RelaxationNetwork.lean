module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Helber, Oliver Bachtler, Tom
   Wüllner, "Optimal Refinement in Dynamic Discretisation Discovery for Continuous-Time Service
   Network Design", arXiv:2609.39269, https://arxiv.org/abs/2609.39269. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39269.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Lattice.Nat

/-!
# Time-Expanded Network Foundations and Generic Flow Engine for R-SND

This module develops the shared infrastructure underlying the integer programming formulations of
R-SND and stronger R-SND: consolidation merging via ceiling-division subadditivity, timed transport
and holding arcs, the key linking equivalence, and the generic single-commodity path/flow and
multi-commodity cost/solution bridges, all under standard Lean axioms.

## Main declarations

- `SNDSolution.ceilDiv_add_le`, `SNDSolution.ceilDiv_sum_le`, `SNDSolution.mergeByKey`,
  `SNDSolution.mergeByKeyMap`, `SNDSolution.exists_orig_of_mem_mergeByKey`,
  `SNDSolution.mergeSameInterval`:
  ceiling-division subadditivity and consolidation merging.
- `TransportArc`, `headTime`, `nodeTimes`, `tailTime`, `headTime_le_tailTime_iff`,
  `ConsecHoldingArc`, `HoldingArc`, `consecHoldingArc_reachable_iff`, `holdingArc_reachable_iff`,
  `TransportArc.AvailableFor`, `oHat`, `dHat`:
  the time-expanded network $D_{\mathcal{T}}$ and commodity subnetwork primitives.
- `path_to_ten_flow`, `ten_flow_to_path`, `merged_solution_obj_eq`, `xy_to_solution`:
  generic timed-network flow/path and cost/solution bridges.
-/

public section

namespace Papers.arxiv_2609_39269

open TauCeti

universe u v

/-! ### Part 1: Ceiling Division Subadditivity and Consolidation Merging -/

namespace SNDSolution

@[simp]
lemma ceilDiv_zero (u : ℕ) : ceilDiv 0 u = 0 := by
  rw [ceilDiv_def]
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp
  · exact Nat.div_eq_of_lt (by omega)

lemma ceilDiv_le_iff {a u k : ℕ} (hu : 0 < u) : ceilDiv a u ≤ k ↔ a ≤ u * k := by
  rw [ceilDiv_def]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [Nat.div_eq_of_lt (show u - 1 < u by omega)]
  · rw [Nat.div_le_iff_le_mul_add_pred hu]
    have hmul : u * k = k * u := Nat.mul_comm u k
    omega

lemma le_mul_ceilDiv (a : ℕ) {u : ℕ} (hu : 0 < u) : a ≤ u * ceilDiv a u :=
  (ceilDiv_le_iff hu).mp le_rfl

lemma ceilDiv_add_le (a b : ℕ) {u : ℕ} (hu : 0 < u) :
    ceilDiv (a + b) u ≤ ceilDiv a u + ceilDiv b u := by
  rw [ceilDiv_le_iff hu, Nat.mul_add]
  exact Nat.add_le_add (le_mul_ceilDiv a hu) (le_mul_ceilDiv b hu)

lemma ceilDiv_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) {u : ℕ} (hu : 0 < u) :
    ceilDiv (∑ i ∈ s, f i) u ≤ ∑ i ∈ s, ceilDiv (f i) u := by
  rw [ceilDiv_le_iff hu, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => le_mul_ceilDiv (f i) hu

section Merge

variable {V : Type u} {K : Type v} [Fintype V] [Fintype K] [Nonempty K]

private noncomputable def mergeFiber {I : SNDInstance V K} (S : SNDSolution I)
    (h : Consolidation V K → ℕ × ℕ) (p : V × V × (ℕ × ℕ)) : Finset (Consolidation V K) := by
  classical
  exact S.consolidations.filter fun c => c.src = p.1 ∧ c.dst = p.2.1 ∧ h c = p.2.2

private noncomputable def mkMergedCons {I : SNDInstance V K} (S : SNDSolution I)
    (h : Consolidation V K → ℕ × ℕ) (p : V × V × (ℕ × ℕ)) : Consolidation V K := by
  classical
  exact ⟨p.1, p.2.1, (mergeFiber S h p).biUnion fun c => c.commodities⟩

private noncomputable def mergeKeys {I : SNDInstance V K} (S : SNDSolution I)
    (h : Consolidation V K → ℕ × ℕ) : Finset (V × V × (ℕ × ℕ)) := by
  classical
  exact S.consolidations.image fun c => (c.src, c.dst, h c)

private lemma mkMergedCons_injOn {I : SNDInstance V K} (S : SNDSolution I)
    (h : Consolidation V K → ℕ × ℕ) :
    Set.InjOn (mkMergedCons S h) (mergeKeys S h : Set (V × V × (ℕ × ℕ))) := by
  classical
  intro p₁ hp₁ p₂ hp₂ heq
  rcases Finset.mem_image.mp hp₁ with ⟨c₁, hc₁, rfl⟩
  rcases Finset.mem_image.mp hp₂ with ⟨c₂, hc₂, rfl⟩
  have hsrc : c₁.src = c₂.src := congrArg (fun c => c.src) heq
  have hdst : c₁.dst = c₂.dst := congrArg (fun c => c.dst) heq
  have hcomm : (mkMergedCons S h (c₁.src, c₁.dst, h c₁)).commodities =
      (mkMergedCons S h (c₂.src, c₂.dst, h c₂)).commodities :=
    congrArg Consolidation.commodities heq
  obtain ⟨k, hk⟩ := S.cons_nonempty c₁ hc₁
  have hk₁ : k ∈ (mkMergedCons S h (c₁.src, c₁.dst, h c₁)).commodities :=
    Finset.mem_biUnion.mpr ⟨c₁, Finset.mem_filter.mpr ⟨hc₁, rfl, rfl, rfl⟩, hk⟩
  rw [hcomm] at hk₁
  rcases Finset.mem_biUnion.mp hk₁ with ⟨c₃, hc₃, hk₃⟩
  rcases Finset.mem_filter.mp hc₃ with ⟨hc₃m, hsrc₃, hdst₃, hh₃⟩
  have hpath := S.mem_path_of_cons c₁ hc₁ k hk
  have hc_eq : c₁ = c₃ := (S.consolidationOf_eq hpath hc₁ rfl rfl hk).trans
    (S.consolidationOf_eq hpath hc₃m (hsrc₃.trans hsrc.symm) (hdst₃.trans hdst.symm) hk₃).symm
  subst hc_eq
  exact Prod.ext hsrc (Prod.ext hdst hh₃)

/-- Merge all consolidations in `S` sharing the same arc and key `h c`. -/
noncomputable def mergeByKey {I : SNDInstance V K} (S : SNDSolution I)
    (h : Consolidation V K → ℕ × ℕ) : SNDSolution I where
  path := S.path
  path_isPath := S.path_isPath
  consolidations := by
    classical
    exact (mergeKeys S h).image (mkMergedCons S h)
  cons_adj c' hc' := by
    classical
    rcases Finset.mem_image.mp hc' with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hp with ⟨c, hc, rfl⟩
    exact S.cons_adj c hc
  cons_nonempty c' hc' := by
    classical
    rcases Finset.mem_image.mp hc' with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hp with ⟨c, hc, rfl⟩
    obtain ⟨k, hk⟩ := S.cons_nonempty c hc
    exact ⟨k, Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, rfl, rfl, rfl⟩, hk⟩⟩
  unique_on_path k x y hxy := by
    classical
    obtain ⟨c, ⟨hc, hsrc, hdst, hk⟩, huniq⟩ := S.unique_on_path k x y hxy
    refine ⟨mkMergedCons S h (x, y, h c),
      ⟨Finset.mem_image.mpr ⟨(x, y, h c),
        Finset.mem_image.mpr ⟨c, hc, by simp [hsrc, hdst]⟩, rfl⟩, rfl, rfl,
        Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hsrc, hdst, rfl⟩, hk⟩⟩, ?_⟩
    rintro c' ⟨hc', hsrc', hdst', hk'⟩
    rcases Finset.mem_image.mp hc' with ⟨p, _, rfl⟩
    rcases Finset.mem_biUnion.mp hk' with ⟨c₂, hc₂, hk₂⟩
    rcases Finset.mem_filter.mp hc₂ with ⟨hc₂m, hsrc₂, hdst₂, hh₂⟩
    have hc₂eq : c₂ = c := huniq c₂ ⟨hc₂m, hsrc₂.trans hsrc', hdst₂.trans hdst', hk₂⟩
    subst hc₂eq
    rw [show p = (x, y, h c₂) from Prod.ext hsrc' (Prod.ext hdst' hh₂.symm)]
  mem_path_of_cons c' hc' k hk' := by
    classical
    rcases Finset.mem_image.mp hc' with ⟨p, _, rfl⟩
    rcases Finset.mem_biUnion.mp hk' with ⟨c, hc, hk⟩
    rcases Finset.mem_filter.mp hc with ⟨hcm, hsrc, hdst, _⟩
    simpa [mkMergedCons, hsrc, hdst] using S.mem_path_of_cons c hcm k hk

/-- Induced interval assignment on `S.mergeByKey h`. -/
noncomputable def mergeByKeyMap {I : SNDInstance V K} (S : SNDSolution I)
    (h : Consolidation V K → ℕ × ℕ) (c' : Consolidation V K) : ℕ × ℕ := by
  classical
  exact if hc : ∃ p ∈ mergeKeys S h, mkMergedCons S h p = c' then hc.choose.2.2 else (0, 0)

lemma mergeByKey_path {I : SNDInstance V K} (S : SNDSolution I)
    (h : Consolidation V K → ℕ × ℕ) : (S.mergeByKey h).path = S.path := by rfl

private lemma mergeByKeyMap_mkMerged {I : SNDInstance V K} (S : SNDSolution I)
    (h : Consolidation V K → ℕ × ℕ) {p : V × V × (ℕ × ℕ)} (hp : p ∈ mergeKeys S h) :
    S.mergeByKeyMap h (mkMergedCons S h p) = p.2.2 := by
  classical
  have hex : ∃ q ∈ mergeKeys S h, mkMergedCons S h q = mkMergedCons S h p := ⟨p, hp, rfl⟩
  simp only [mergeByKeyMap, hex, ↓reduceDIte]
  rw [mkMergedCons_injOn S h hex.choose_spec.1 hp hex.choose_spec.2]

/-- Every commodity in a merged consolidation originates from an original consolidation with the
same arc and interval key. -/
lemma exists_orig_of_mem_mergeByKey {I : SNDInstance V K} (S : SNDSolution I)
    (h : Consolidation V K → ℕ × ℕ) {c' : Consolidation V K}
    (hc' : c' ∈ (S.mergeByKey h).consolidations) {k : K} (hk' : k ∈ c'.commodities) :
    ∃ c ∈ S.consolidations, c.src = c'.src ∧ c.dst = c'.dst ∧
      k ∈ c.commodities ∧ h c = S.mergeByKeyMap h c' := by
  classical
  change c' ∈ (mergeKeys S h).image (mkMergedCons S h) at hc'
  rcases Finset.mem_image.mp hc' with ⟨p, hp, rfl⟩
  rcases Finset.mem_biUnion.mp hk' with ⟨c, hc, hk⟩
  rcases Finset.mem_filter.mp hc with ⟨hcm, hs, hd, hh⟩
  exact ⟨c, hcm, hs, hd, hk, hh.trans (mergeByKeyMap_mkMerged S h hp).symm⟩

lemma mergeByKey_cost_le {I : SNDInstance V K} (S : SNDSolution I)
    (h : Consolidation V K → ℕ × ℕ) : (S.mergeByKey h).cost ≤ S.cost := by
  classical
  rw [cost_def, cost_def, mergeByKey_path]
  refine Nat.add_le_add_left ?_ _
  change ∑ c' ∈ (mergeKeys S h).image (mkMergedCons S h), _ ≤ _
  rw [Finset.sum_image (mkMergedCons_injOn S h)]
  have hkey_le : ∀ p ∈ mergeKeys S h,
      I.vehCost p.1 p.2.1 *
        ceilDiv (∑ k ∈ (mergeFiber S h p).biUnion (fun c => c.commodities), I.demand k)
          (I.vehCap p.1 p.2.1) ≤
      ∑ c ∈ mergeFiber S h p,
        I.vehCost c.src c.dst *
          ceilDiv (∑ k ∈ c.commodities, I.demand k) (I.vehCap c.src c.dst) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨c₀, hc₀, rfl⟩
    have hdisj : (mergeFiber S h (c₀.src, c₀.dst, h c₀) : Set (Consolidation V K)).PairwiseDisjoint
        (fun c => c.commodities) := fun c₁ hc₁ c₂ hc₂ hne => by
      change Disjoint c₁.commodities c₂.commodities
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      rcases Finset.mem_filter.mp hc₁ with ⟨hc₁m, hs₁, hd₁, _⟩
      rcases Finset.mem_filter.mp hc₂ with ⟨hc₂m, hs₂, hd₂, _⟩
      have hpath := S.mem_path_of_cons c₁ hc₁m k hk₁
      exact hne ((S.consolidationOf_eq hpath hc₁m rfl rfl hk₁).trans
        (S.consolidationOf_eq hpath hc₂m (hs₂.trans hs₁.symm) (hd₂.trans hd₁.symm) hk₂).symm)
    rw [Finset.sum_biUnion hdisj]
    calc I.vehCost c₀.src c₀.dst *
            ceilDiv (∑ c ∈ mergeFiber S h (c₀.src, c₀.dst, h c₀),
              ∑ k ∈ c.commodities, I.demand k) (I.vehCap c₀.src c₀.dst)
        ≤ I.vehCost c₀.src c₀.dst *
            ∑ c ∈ mergeFiber S h (c₀.src, c₀.dst, h c₀),
              ceilDiv (∑ k ∈ c.commodities, I.demand k) (I.vehCap c₀.src c₀.dst) :=
          Nat.mul_le_mul_left _ (ceilDiv_sum_le _ _ (I.vehCap_pos _ _ (S.cons_adj c₀ hc₀)))
      _ = ∑ c ∈ mergeFiber S h (c₀.src, c₀.dst, h c₀),
            I.vehCost c.src c.dst *
              ceilDiv (∑ k ∈ c.commodities, I.demand k) (I.vehCap c.src c.dst) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c hc => by
            rcases Finset.mem_filter.mp hc with ⟨_, hs, hd, _⟩; rw [hs, hd]
  calc ∑ p ∈ mergeKeys S h,
        I.vehCost (mkMergedCons S h p).src (mkMergedCons S h p).dst *
          ceilDiv (∑ k ∈ (mkMergedCons S h p).commodities, I.demand k)
            (I.vehCap (mkMergedCons S h p).src (mkMergedCons S h p).dst)
      ≤ ∑ p ∈ mergeKeys S h, ∑ c ∈ mergeFiber S h p,
          I.vehCost c.src c.dst *
            ceilDiv (∑ k ∈ c.commodities, I.demand k) (I.vehCap c.src c.dst) :=
        Finset.sum_le_sum hkey_le
    _ = ∑ c ∈ S.consolidations,
          I.vehCost c.src c.dst *
            ceilDiv (∑ k ∈ c.commodities, I.demand k) (I.vehCap c.src c.dst) := by
        have hfib : ∀ p, mergeFiber S h p =
            S.consolidations.filter (fun c => (c.src, c.dst, h c) = p) := fun p => by
          ext c; simp [mergeFiber, Prod.ext_iff]
        simp_rw [hfib]
        exact Finset.sum_fiberwise_of_maps_to
          (fun c hc => Finset.mem_image.mpr ⟨c, hc, rfl⟩) _

lemma mergeByKey_distinct {I : SNDInstance V K} (S : SNDSolution I)
    (h : Consolidation V K → ℕ × ℕ) :
    ∀ c₁ ∈ (S.mergeByKey h).consolidations, ∀ c₂ ∈ (S.mergeByKey h).consolidations,
      c₁.src = c₂.src → c₁.dst = c₂.dst →
      S.mergeByKeyMap h c₁ = S.mergeByKeyMap h c₂ → c₁ = c₂ := by
  classical
  intro c₁ hc₁ c₂ hc₂ hsrc hdst hh
  rcases Finset.mem_image.mp hc₁ with ⟨p₁, hp₁, rfl⟩
  rcases Finset.mem_image.mp hc₂ with ⟨p₂, hp₂, rfl⟩
  rw [mergeByKeyMap_mkMerged S h hp₁, mergeByKeyMap_mkMerged S h hp₂] at hh
  rw [show p₁ = p₂ from Prod.ext hsrc (Prod.ext hdst hh)]

/-- Consolidation merging lemma (`sections/relaxation-mip.tex:54-56`): merging consolidations of a
$\mathcal{T}$-representable solution sharing the same arc and interval preserves paths and
$\mathcal{T}$-representability, does not increase cost, and ensures distinct consolidations on the
same arc use distinct intervals. -/
theorem mergeSameInterval {I : SNDInstance V K} (S : SNDSolution I)
    (T : TimeDiscretisation I) (h : Consolidation V K → ℕ × ℕ)
    (hrep : S.IsRepresentableWith T h) :
    ∃ (S' : SNDSolution I) (h' : Consolidation V K → ℕ × ℕ),
      S'.path = S.path ∧ S'.IsRepresentableWith T h' ∧ S'.cost ≤ S.cost ∧
      (∀ c₁ ∈ S'.consolidations, ∀ c₂ ∈ S'.consolidations,
        c₁.src = c₂.src → c₁.dst = c₂.dst → h' c₁ = h' c₂ → c₁ = c₂) := by
  refine ⟨S.mergeByKey h, S.mergeByKeyMap h, rfl, ?_, S.mergeByKey_cost_le h,
    S.mergeByKey_distinct h⟩
  rw [isRepresentableWith_def] at hrep ⊢
  refine ⟨?_, ?_, ?_⟩
  · intro c' hc'
    obtain ⟨k, hk'⟩ := (S.mergeByKey h).cons_nonempty c' hc'
    obtain ⟨c, hc, hs, hd, _, hh⟩ := S.exists_orig_of_mem_mergeByKey h hc' hk'
    rw [← hs, ← hd, ← hh]; exact hrep.1 c hc
  · intro c' hc' k hk'
    obtain ⟨c, hc, hs, hd, hk, hh⟩ := S.exists_orig_of_mem_mergeByKey h hc' hk'
    rw [← hs, ← hd, ← hh]; exact hrep.2.1 c hc k hk
  · intro c₁' hc₁' c₂' hc₂' k hk₁' hk₂' hdst
    obtain ⟨c₁, hc₁, hs₁, hd₁, hk₁, hh₁⟩ := S.exists_orig_of_mem_mergeByKey h hc₁' hk₁'
    obtain ⟨c₂, hc₂, hs₂, hd₂, hk₂, hh₂⟩ := S.exists_orig_of_mem_mergeByKey h hc₂' hk₂'
    rw [← hs₁, ← hd₁, ← hh₁, ← hh₂]
    exact hrep.2.2 c₁ hc₁ c₂ hc₂ k hk₁ hk₂ (hd₁.trans (hdst.trans hs₂.symm))

end Merge

end SNDSolution

/-! ### Part 2: Time-Expanded Network $D_{\mathcal{T}}$ and Holding Arcs -/

/-- A holding arc connecting consecutive time points at a node for a family of node time sets
`pts : V → Finset ℕ`. -/
@[ext]
structure ConsecHoldingArc {V : Type u} (pts : V → Finset ℕ) where
  /-- Physical node $v$. -/
  node : V
  /-- Tail time $t_1 \in \mathrm{pts}(v)$. -/
  t₁ : ℕ
  /-- Head time $t_2 \in \mathrm{pts}(v)$. -/
  t₂ : ℕ
  /-- $t_1 \in \mathrm{pts}(v)$. -/
  t₁_mem : t₁ ∈ pts node
  /-- $t_2 \in \mathrm{pts}(v)$. -/
  t₂_mem : t₂ ∈ pts node
  /-- Strict time increase $t_1 < t_2$. -/
  lt : t₁ < t₂
  /-- Consecutiveness: no point of $\mathrm{pts}(v)$ lies strictly between $t_1$ and $t_2$. -/
  consecutive : ∀ t ∈ pts node, t ≤ t₁ ∨ t₂ ≤ t

noncomputable instance instFintypeConsecHoldingArc {V : Type u} [Fintype V] (pts : V → Finset ℕ) :
    Fintype (ConsecHoldingArc pts) := by
  let f : ConsecHoldingArc pts → Σ v : V, {t // t ∈ pts v} × {t // t ∈ pts v} :=
    fun e => ⟨e.node, (⟨e.t₁, e.t₁_mem⟩, ⟨e.t₂, e.t₂_mem⟩)⟩
  have hf : Function.Injective f := fun e₁ e₂ h => by
    have hn : e₁.node = e₂.node := congrArg Sigma.fst h
    cases e₁; cases e₂; dsimp only at hn; subst hn
    have hp := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have h1 := congrArg (fun x => x.1.val) hp
    have h2 := congrArg (fun x => x.2.val) hp
    subst h1; subst h2; rfl
  have : Finite (ConsecHoldingArc pts) := Finite.of_injective f hf
  exact Fintype.ofFinite _

/-- Holding arcs for `pts` link `(v, t₁)` to `(v, t₂)` iff `t₁ ≤ t₂`. -/
theorem consecHoldingArc_reachable_iff {V : Type u} (pts : V → Finset ℕ)
    {v : V} {t₁ t₂ : ℕ} (h₁ : t₁ ∈ pts v) (h₂ : t₂ ∈ pts v) :
    Relation.ReflTransGen
        (fun s t => ∃ e : ConsecHoldingArc pts, e.node = v ∧ e.t₁ = s ∧ e.t₂ = t) t₁ t₂ ↔
      t₁ ≤ t₂ := by
  constructor
  · intro h
    clear h₁ h₂
    induction h with
    | refl => exact le_rfl
    | tail _ hstep ih => rcases hstep with ⟨e, _, rfl, rfl⟩; exact ih.trans e.lt.le
  · intro hle
    induction hdiff : t₂ - t₁ using Nat.strong_induction_on generalizing t₁ with
    | ind d ih =>
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Relation.ReflTransGen.refl
      · let s := (pts v).filter (t₁ < ·)
        have hs : s.Nonempty := ⟨t₂, Finset.mem_filter.mpr ⟨h₂, hlt⟩⟩
        let t' := s.min' hs
        have ht' := Finset.mem_filter.mp (Finset.min'_mem s hs)
        have ht'_le : t' ≤ t₂ := Finset.min'_le s t₂ (Finset.mem_filter.mpr ⟨h₂, hlt⟩)
        exact Relation.ReflTransGen.head
          ⟨⟨v, t₁, t', h₁, ht'.1, ht'.2, fun t ht => by
            by_cases hgt : t₁ < t
            · exact Or.inr (Finset.min'_le s t (Finset.mem_filter.mpr ⟨ht, hgt⟩))
            · exact Or.inl (by omega)⟩, rfl, rfl, rfl⟩
          (ih (t₂ - t') (by omega) ht'.1 ht'_le rfl)

section TransportAndNetwork

variable {V : Type u} {K : Type v} [Fintype V] [Fintype K] [Nonempty K]

/-- A timed transport arc $b = (uv, [l, r)) \in A_{\mathrm{T}}$ (`sections/relaxation-mip.tex:5`).
-/
@[ext]
structure TransportArc (I : SNDInstance V K) (T : TimeDiscretisation I) where
  /-- Tail physical node $u$. -/
  src : V
  /-- Head physical node $v$. -/
  dst : V
  /-- Lower endpoint $l$ of $[l, r)$. -/
  l : ℕ
  /-- Upper endpoint $r$ of $[l, r)$. -/
  r : ℕ
  /-- Underlying arc $uv \in A(D)$. -/
  adj : I.network.Adj src dst
  /-- The half-open interval $[l, r)$ lies in $\mathcal{T}_{uv}^I$. -/
  isInterval : T.IsInterval src dst l r

noncomputable instance instFintypeTransportArc (I : SNDInstance V K) (T : TimeDiscretisation I) :
    Fintype (TransportArc I T) := by
  let f : TransportArc I T → V × V × Fin (I.horizon + 1) × Fin (I.horizon + 1) := fun b =>
    (b.src, b.dst,
      ⟨b.l, Nat.lt_succ_of_le (T.le_horizon _ _ _ ((T.isInterval_iff ..).mp b.isInterval).1)⟩,
      ⟨b.r, Nat.lt_succ_of_le (T.le_horizon _ _ _ ((T.isInterval_iff ..).mp b.isInterval).2.1)⟩)
  have hf : Function.Injective f := fun b₁ b₂ h => by
    ext
    · exact congrArg Prod.fst h
    · exact congrArg (fun p => p.2.1) h
    · exact congrArg (fun p => p.2.2.1.val) h
    · exact congrArg (fun p => p.2.2.2.val) h
  have : Finite (TransportArc I T) := Finite.of_injective f hf
  exact Fintype.ofFinite _

instance instDecidableEqTransportArc [DecidableEq V] {I : SNDInstance V K}
    {T : TimeDiscretisation I} : DecidableEq (TransportArc I T) := fun a b =>
  decidable_of_iff (a.src = b.src ∧ a.dst = b.dst ∧ a.l = b.l ∧ a.r = b.r)
    ⟨fun ⟨h1, h2, h3, h4⟩ => TransportArc.ext h1 h2 h3 h4,
     fun h => by subst h; exact ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Head arrival time $\min I + \tau(a)$ of a transport arc $b = (a, I)$. -/
def headTime {I : SNDInstance V K} {T : TimeDiscretisation I} (b : TransportArc I T) : ℕ :=
  b.l + I.travelTime b.src b.dst

@[simp]
lemma headTime_apply {I : SNDInstance V K} {T : TimeDiscretisation I} (b : TransportArc I T) :
    headTime b = b.l + I.travelTime b.src b.dst := by rfl

/-- Derived node time discretisation
$\mathcal{T}_v = \{0\} \cup \{l + \tau(uv) : (uv, [l, r)) \in A_{\mathrm{T}}\}$
(`sections/relaxation-mip.tex:10`). -/
noncomputable def nodeTimes (I : SNDInstance V K) (T : TimeDiscretisation I) (v : V) :
    Finset ℕ := by
  classical
  exact insert 0 ((Finset.univ.filter (fun b : TransportArc I T => b.dst = v)).image headTime)

lemma zero_mem_nodeTimes (I : SNDInstance V K) (T : TimeDiscretisation I) (v : V) :
    0 ∈ nodeTimes I T v := Finset.mem_insert_self 0 _

lemma nodeTimes_nonempty (I : SNDInstance V K) (T : TimeDiscretisation I) (v : V) :
    (nodeTimes I T v).Nonempty := ⟨0, zero_mem_nodeTimes I T v⟩

lemma headTime_mem_nodeTimes (I : SNDInstance V K) (T : TimeDiscretisation I)
    (b : TransportArc I T) : headTime b ∈ nodeTimes I T b.dst := by
  classical
  exact Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, rfl⟩, rfl⟩)

lemma mem_nodeTimes_iff (I : SNDInstance V K) (T : TimeDiscretisation I) (v : V) (t : ℕ) :
    t ∈ nodeTimes I T v ↔ t = 0 ∨ ∃ b : TransportArc I T, b.dst = v ∧ headTime b = t := by
  classical
  simp [nodeTimes]

/-- Tail departure time $\max \{t \in \mathcal{T}_u : t \le r - 1\}$ of a transport arc
(`sections/relaxation-mip.tex:14`). -/
noncomputable def tailTime (I : SNDInstance V K) (T : TimeDiscretisation I)
    (b : TransportArc I T) : ℕ :=
  ((nodeTimes I T b.src).filter (· ≤ b.r - 1)).max'
    ⟨0, Finset.mem_filter.mpr ⟨zero_mem_nodeTimes I T b.src, Nat.zero_le _⟩⟩

lemma tailTime_mem_nodeTimes (I : SNDInstance V K) (T : TimeDiscretisation I)
    (b : TransportArc I T) : tailTime I T b ∈ nodeTimes I T b.src := by
  unfold tailTime
  exact (Finset.mem_filter.mp (Finset.max'_mem _ _)).1

lemma tailTime_le (I : SNDInstance V K) (T : TimeDiscretisation I) (b : TransportArc I T) :
    tailTime I T b ≤ b.r - 1 := by
  unfold tailTime
  exact (Finset.mem_filter.mp
    (Finset.max'_mem ((nodeTimes I T b.src).filter (· ≤ b.r - 1))
      ⟨0, Finset.mem_filter.mpr ⟨zero_mem_nodeTimes I T b.src, Nat.zero_le _⟩⟩)).2

lemma le_tailTime (I : SNDInstance V K) (T : TimeDiscretisation I) {b : TransportArc I T} {t : ℕ}
    (ht : t ∈ nodeTimes I T b.src) (hle : t ≤ b.r - 1) : t ≤ tailTime I T b :=
  Finset.le_max' _ t (Finset.mem_filter.mpr ⟨ht, hle⟩)

/-- Key linking equivalence (`sections/relaxation-mip.tex:58-60`): consecutive transport arcs
`b₁`, `b₂` with `b₁.dst = b₂.src` are linkable in $D_{\mathcal{T}}$ iff
$\min I_1 + \tau(a_1) \le \max I_2$. -/
theorem headTime_le_tailTime_iff (I : SNDInstance V K) (T : TimeDiscretisation I)
    {b₁ b₂ : TransportArc I T} (h : b₁.dst = b₂.src) :
    headTime b₁ ≤ tailTime I T b₂ ↔ b₁.l + I.travelTime b₁.src b₁.dst ≤ b₂.r - 1 :=
  ⟨fun hle => hle.trans (tailTime_le I T b₂),
    fun hle => le_tailTime I T (h ▸ headTime_mem_nodeTimes I T b₁) hle⟩

/-- Holding arcs $A_{\mathrm{H}}$ of $D_{\mathcal{T}}$ (`sections/relaxation-mip.tex:15`). -/
abbrev HoldingArc (I : SNDInstance V K) (T : TimeDiscretisation I) :=
  ConsecHoldingArc (nodeTimes I T)

/-- Holding arcs in $D_{\mathcal{T}}$ link $(v, t_1)$ to $(v, t_2)$ iff $t_1 \le t_2$
(`sections/relaxation-mip.tex:60`). -/
theorem holdingArc_reachable_iff (I : SNDInstance V K) (T : TimeDiscretisation I)
    {v : V} {t₁ t₂ : ℕ} (h₁ : t₁ ∈ nodeTimes I T v) (h₂ : t₂ ∈ nodeTimes I T v) :
    Relation.ReflTransGen
        (fun s t => ∃ e : HoldingArc I T, e.node = v ∧ e.t₁ = s ∧ e.t₂ = t) t₁ t₂ ↔
      t₁ ≤ t₂ :=
  consecHoldingArc_reachable_iff (nodeTimes I T) h₁ h₂

/-- Availability of transport arc $b = (a, [l, r))$ for commodity $k$: $I \cap I_k(a) \neq
\emptyset$ (`sections/relaxation-mip.tex:17`). -/
def TransportArc.AvailableFor {I : SNDInstance V K} {T : TimeDiscretisation I}
    (b : TransportArc I T) (k : K) : Prop :=
  ∃ t ∈ I.dispatchInterval k b.src b.dst, b.l ≤ t ∧ t < b.r

@[simp]
lemma TransportArc.availableFor_iff {I : SNDInstance V K} {T : TimeDiscretisation I}
    (b : TransportArc I T) (k : K) :
    b.AvailableFor k ↔ ∃ t ∈ I.dispatchInterval k b.src b.dst, b.l ≤ t ∧ t < b.r := by rfl

/-- Timed origin $\hat{o}_k = (o_k, 0)$ (`sections/relaxation-mip.tex:20`). -/
def oHat (I : SNDInstance V K) (k : K) : V × ℕ := (I.origin k, 0)

@[simp]
lemma oHat_apply (I : SNDInstance V K) (k : K) : oHat I k = (I.origin k, 0) := by rfl

/-- Timed destination $\hat{d}_k = (d_k, \max \mathcal{T}_{d_k})$
(`sections/relaxation-mip.tex:20`). -/
noncomputable def dHat (I : SNDInstance V K) (T : TimeDiscretisation I) (k : K) : V × ℕ :=
  (I.dest k, (nodeTimes I T (I.dest k)).max' (nodeTimes_nonempty I T (I.dest k)))

lemma dHat_def (I : SNDInstance V K) (T : TimeDiscretisation I) (k : K) :
    dHat I T k =
      (I.dest k, (nodeTimes I T (I.dest k)).max' (nodeTimes_nonempty I T (I.dest k))) := by rfl

lemma oHat_ne_dHat (I : SNDInstance V K) (T : TimeDiscretisation I) (k : K) :
    oHat I k ≠ dHat I T k := fun h => I.origin_ne_dest k (congrArg Prod.fst h)

end TransportAndNetwork

/-! ### Part 3: Generic Timed-Network Flow/Path Engine and Solution Bridges -/

lemma sum_filter_sum_type {α β : Type*} [Fintype α] [Fintype β]
    (P : α ⊕ β → Prop) [DecidablePred P] (f : α ⊕ β → ℤ) :
    ∑ e ∈ Finset.univ.filter P, f e =
      (∑ a ∈ Finset.univ.filter (fun a => P (Sum.inl a)), f (Sum.inl a)) +
      (∑ b ∈ Finset.univ.filter (fun b => P (Sum.inr b)), f (Sum.inr b)) := by
  simp_rw [Finset.sum_filter, Fintype.sum_sum_type]

section FlowEngine

variable {V : Type u}

private lemma consecHoldingArc_unique_out {pts : V → Finset ℕ}
    {e₁ e₂ : ConsecHoldingArc pts} (hn : e₁.node = e₂.node) (h1 : e₁.t₁ = e₂.t₁) : e₁ = e₂ := by
  rcases e₁ with ⟨n₁, a₁, b₁, ha₁, hb₁, hlt₁, hc₁⟩
  rcases e₂ with ⟨n₂, a₂, b₂, ha₂, hb₂, hlt₂, hc₂⟩
  dsimp only at hn h1; subst hn; subst h1
  have h2 : b₁ = b₂ := le_antisymm
    ((hc₁ b₂ hb₂).resolve_left (by omega)) ((hc₂ b₁ hb₁).resolve_left (by omega))
  subst h2; rfl

private lemma consecHoldingArc_unique_in {pts : V → Finset ℕ}
    {e₁ e₂ : ConsecHoldingArc pts} (hn : e₁.node = e₂.node) (h2 : e₁.t₂ = e₂.t₂) : e₁ = e₂ := by
  rcases e₁ with ⟨n₁, a₁, b₁, ha₁, hb₁, hlt₁, hc₁⟩
  rcases e₂ with ⟨n₂, a₂, b₂, ha₂, hb₂, hlt₂, hc₂⟩
  dsimp only at hn h2; subst hn; subst h2
  have h1 : a₁ = a₂ := le_antisymm
    ((hc₂ a₁ ha₁).resolve_right (by omega)) ((hc₁ a₂ ha₂).resolve_right (by omega))
  subst h1; rfl

private lemma holdingSegment_netOutflow [Fintype V] [DecidableEq V] {pts : V → Finset ℕ}
    (v : V) {t₁ t₂ : ℕ} (ht₁ : t₁ ∈ pts v) (ht₂ : t₂ ∈ pts v) (hle : t₁ ≤ t₂)
    (t : ℕ) (ht : t ∈ pts v) :
    (∑ e ∈ Finset.univ.filter (fun e : ConsecHoldingArc pts => e.node = v ∧ e.t₁ = t),
        (if e.node = v ∧ t₁ ≤ e.t₁ ∧ e.t₂ ≤ t₂ then (1 : ℤ) else 0)) -
      (∑ e ∈ Finset.univ.filter (fun e : ConsecHoldingArc pts => e.node = v ∧ e.t₂ = t),
        (if e.node = v ∧ t₁ ≤ e.t₁ ∧ e.t₂ ≤ t₂ then (1 : ℤ) else 0)) =
      (if t = t₁ then (1 : ℤ) else 0) - (if t = t₂ then (1 : ℤ) else 0) := by
  classical
  have hout :
      (∑ e ∈ Finset.univ.filter (fun e : ConsecHoldingArc pts => e.node = v ∧ e.t₁ = t),
          (if e.node = v ∧ t₁ ≤ e.t₁ ∧ e.t₂ ≤ t₂ then (1 : ℤ) else 0)) =
        if t₁ ≤ t ∧ t < t₂ then 1 else 0 := by
    by_cases hcond : t₁ ≤ t ∧ t < t₂
    · simp only [hcond]
      let s := (pts v).filter (t < ·)
      have hs : s.Nonempty := ⟨t₂, Finset.mem_filter.mpr ⟨ht₂, hcond.2⟩⟩
      let t' := s.min' hs
      have ht' := Finset.mem_filter.mp (Finset.min'_mem s hs)
      have ht'_le : t' ≤ t₂ := Finset.min'_le s t₂ (Finset.mem_filter.mpr ⟨ht₂, hcond.2⟩)
      let e₀ : ConsecHoldingArc pts := ⟨v, t, t', ht, ht'.1, ht'.2, fun u hu => by
        by_cases hgt : t < u
        · exact Or.inr (Finset.min'_le s u (Finset.mem_filter.mpr ⟨hu, hgt⟩))
        · exact Or.inl (by omega)⟩
      have hfilt : Finset.univ.filter (fun e : ConsecHoldingArc pts => e.node = v ∧ e.t₁ = t) =
          {e₀} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => consecHoldingArc_unique_out h.1 h.2, fun h => by subst h; exact ⟨rfl, rfl⟩⟩
      rw [hfilt, Finset.sum_singleton]
      exact ite_eq_left_iff.mpr fun h => absurd ⟨rfl, hcond.1, ht'_le⟩ h
    · simp only [hcond, ↓reduceIte]
      exact Finset.sum_eq_zero fun e he => ite_eq_right_iff.mpr fun ⟨_, ha, hb⟩ => by
        rcases Finset.mem_filter.mp he with ⟨_, _, h1⟩
        exact absurd ⟨h1 ▸ ha, lt_of_lt_of_le (h1 ▸ e.lt) hb⟩ hcond
  have hin :
      (∑ e ∈ Finset.univ.filter (fun e : ConsecHoldingArc pts => e.node = v ∧ e.t₂ = t),
          (if e.node = v ∧ t₁ ≤ e.t₁ ∧ e.t₂ ≤ t₂ then (1 : ℤ) else 0)) =
        if t₁ < t ∧ t ≤ t₂ then 1 else 0 := by
    by_cases hcond : t₁ < t ∧ t ≤ t₂
    · simp only [hcond]
      let s := (pts v).filter (· < t)
      have hs : s.Nonempty := ⟨t₁, Finset.mem_filter.mpr ⟨ht₁, hcond.1⟩⟩
      let t' := s.max' hs
      have ht' := Finset.mem_filter.mp (Finset.max'_mem s hs)
      have ht'_ge : t₁ ≤ t' := Finset.le_max' s t₁ (Finset.mem_filter.mpr ⟨ht₁, hcond.1⟩)
      let e₀ : ConsecHoldingArc pts := ⟨v, t', t, ht'.1, ht, ht'.2, fun u hu => by
        by_cases hlt : u < t
        · exact Or.inl (Finset.le_max' s u (Finset.mem_filter.mpr ⟨hu, hlt⟩))
        · exact Or.inr (by omega)⟩
      have hfilt : Finset.univ.filter (fun e : ConsecHoldingArc pts => e.node = v ∧ e.t₂ = t) =
          {e₀} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => consecHoldingArc_unique_in h.1 h.2, fun h => by subst h; exact ⟨rfl, rfl⟩⟩
      rw [hfilt, Finset.sum_singleton]
      exact ite_eq_left_iff.mpr fun h => absurd ⟨rfl, ht'_ge, hcond.2⟩ h
    · simp only [hcond, ↓reduceIte]
      exact Finset.sum_eq_zero fun e he => ite_eq_right_iff.mpr fun ⟨_, ha, hb⟩ => by
        rcases Finset.mem_filter.mp he with ⟨_, _, h2⟩
        exact absurd ⟨lt_of_le_of_lt ha (h2 ▸ e.lt), h2 ▸ hb⟩ hcond
  rw [hout, hin]; split_ifs <;> omega

private lemma sum_filter_eq_mem {α : Type*} [Fintype α] (S : Finset ℕ)
    (P : α → Prop) [DecidablePred P] (g : α → ℕ) (f : α → ℤ) :
    ∑ t ∈ S, ∑ a ∈ Finset.univ.filter (fun a => P a ∧ g a = t), f a =
      ∑ a ∈ Finset.univ.filter (fun a => P a ∧ g a ∈ S), f a := by
  simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hP : P a
  · by_cases hm : g a ∈ S
    · simp only [hP, hm, and_self, ↓reduceIte, true_and]
      rw [Finset.sum_eq_single (g a)]
      · simp
      · intro t _ hne; simp [Ne.symm hne]
      · intro h; exact absurd hm h
    · simp only [hP, hm, and_false, ↓reduceIte, true_and]
      exact Finset.sum_eq_zero fun t ht => by simp [show g a ≠ t from fun h => hm (h ▸ ht)]
  · simp [hP]

private lemma map_fst_walkArcPairs {D : Digraph V} {a b : V} (p : ArrowWalk D.AdjHom a b) :
    (walkArcPairs p).map Prod.fst = p.vertices.dropLast := by
  let : Quiver V := ⟨D.AdjHom⟩
  induction p with
  | nil => simp
  | cons p e ih =>
    rename_i t x
    change (walkArcPairs (ArrowWalk.cons p e)).map Prod.fst = (ArrowWalk.cons p e).vertices.dropLast
    rw [walkArcPairs_cons, List.map_append, List.map_singleton, ih, ArrowWalk.vertices_cons,
      List.concat_eq_append, List.dropLast_append_of_ne_nil (List.cons_ne_nil x []),
      List.dropLast_singleton, List.append_nil]
    have hlast := ArrowWalk.vertices_getLast? (Q := D.AdjHom) p
    exact List.dropLast_append_getLast? t (Option.mem_def.mpr hlast)

private lemma map_snd_walkArcPairs {D : Digraph V} {a b : V} (p : ArrowWalk D.AdjHom a b) :
    (walkArcPairs p).map Prod.snd = p.vertices.tail := by
  let : Quiver V := ⟨D.AdjHom⟩
  induction p with
  | nil => simp
  | cons p e ih =>
    rename_i t x
    change (walkArcPairs (ArrowWalk.cons p e)).map Prod.snd = (ArrowWalk.cons p e).vertices.tail
    rw [walkArcPairs_cons, List.map_append, List.map_singleton, ih, ArrowWalk.vertices_cons,
      List.concat_eq_append, ArrowWalk.vertices_eq_cons_map_target_arrows (Q := D.AdjHom) p]
    simp

private lemma eq_of_mem_of_nodup_map {α β : Type*} {f : α → β} {l : List α}
    (hnd : (l.map f).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hf : f x = f y) : x = y := by
  induction l with
  | nil => cases hx
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (List.mem_map.mpr ⟨y, hy', hf.symm⟩) hnd.1
    · exact absurd (List.mem_map.mpr ⟨x, hx', hf⟩) hnd.1
    · exact ih hnd.2 hx' hy'

private lemma walkArcPairs_nodup_fst {D : Digraph V} {a b : V} {p : ArrowWalk D.AdjHom a b}
    (hp : p.IsPath) : ((walkArcPairs p).map Prod.fst).Nodup := by
  rw [map_fst_walkArcPairs]
  exact ((ArrowWalk.isPath_def p).mp hp).sublist (List.dropLast_sublist _)

private lemma walkArcPairs_nodup_snd {D : Digraph V} {a b : V} {p : ArrowWalk D.AdjHom a b}
    (hp : p.IsPath) : ((walkArcPairs p).map Prod.snd).Nodup := by
  rw [map_snd_walkArcPairs]
  exact ((ArrowWalk.isPath_def p).mp hp).sublist (List.tail_sublist _)

private lemma mem_map_fst_walkArcPairs_iff {D : Digraph V} {a b v : V}
    {p : ArrowWalk D.AdjHom a b} (hp : p.IsPath) :
    (∃ w, (v, w) ∈ walkArcPairs p) ↔ v ∈ p.vertices ∧ v ≠ b := by
  rw [show (∃ w, (v, w) ∈ walkArcPairs p) ↔ v ∈ (walkArcPairs p).map Prod.fst by simp,
    map_fst_walkArcPairs]
  have hlast := ArrowWalk.vertices_getLast? (Q := D.AdjHom) p
  have hne : p.vertices ≠ [] := fun h => by simp [h] at hlast
  have hEq : p.vertices = p.vertices.dropLast ++ [b] := by
    have hget : p.vertices.getLast hne = b :=
      Option.some_injective _ ((List.getLast?_eq_some_getLast hne).symm.trans hlast)
    calc p.vertices = p.vertices.dropLast ++ [p.vertices.getLast hne] :=
          (List.dropLast_append_getLast hne).symm
      _ = p.vertices.dropLast ++ [b] := by rw [hget]
  have hnd : (p.vertices.dropLast ++ [b]).Nodup := hEq ▸ (ArrowWalk.isPath_def p).mp hp
  rw [List.nodup_append] at hnd
  refine ⟨fun hv => ⟨hEq ▸ List.mem_append_left _ hv,
      fun hvb => hnd.2.2 v hv b (List.mem_singleton_self b) hvb⟩, ?_⟩
  rintro ⟨hv, hne_b⟩
  rw [hEq, List.mem_append, List.mem_singleton] at hv
  exact hv.resolve_right hne_b

private lemma mem_map_snd_walkArcPairs_iff {D : Digraph V} {a b v : V}
    {p : ArrowWalk D.AdjHom a b} (hp : p.IsPath) :
    (∃ u, (u, v) ∈ walkArcPairs p) ↔ v ∈ p.vertices ∧ v ≠ a := by
  rw [show (∃ u, (u, v) ∈ walkArcPairs p) ↔ v ∈ (walkArcPairs p).map Prod.snd by simp,
    map_snd_walkArcPairs]
  have hhead := ArrowWalk.vertices_eq_cons_map_target_arrows (Q := D.AdjHom) p
  have hnd : (a :: p.vertices.tail).Nodup := by
    have h1 : p.vertices = a :: p.vertices.tail := by rw [hhead]; simp
    exact h1 ▸ (ArrowWalk.isPath_def p).mp hp
  rw [List.nodup_cons] at hnd
  refine ⟨fun hv => ⟨by rw [hhead]; exact List.mem_cons_of_mem _ (by simpa [hhead] using hv),
      fun hva => hnd.1 (hva ▸ hv)⟩, ?_⟩
  rintro ⟨hv, hne_a⟩
  rw [hhead, List.mem_cons] at hv
  simpa [hhead] using hv.resolve_left hne_a

private lemma sum_filter_unique_indicator {α : Type*} [Fintype α] {P Q R : α → Prop}
    [DecidablePred P] [DecidablePred Q] [DecidablePred R] {a₀ : α}
    (huniq : ∀ a, (P a ∧ Q a) ↔ a = a₀) :
    (∑ a ∈ Finset.univ.filter (fun a => P a ∧ R a),
        ((if Q a then (1 : ℕ) else 0) : ℤ)) = if R a₀ then 1 else 0 := by
  by_cases hR : R a₀
  · simp only [hR, ↓reduceIte]
    have hPa₀ : P a₀ ∧ Q a₀ := (huniq a₀).mpr rfl
    rw [Finset.sum_eq_single a₀]
    · simp [hPa₀.2]
    · intro a ha hne
      simp [show ¬ Q a from fun hQ => hne ((huniq a).mp ⟨(Finset.mem_filter.mp ha).2.1, hQ⟩)]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, hPa₀.1, hR⟩) hnot
  · simp only [hR, ↓reduceIte]
    refine Finset.sum_eq_zero fun a ha => ?_
    rcases Finset.mem_filter.mp ha with ⟨_, hP, hRa⟩
    simp [show ¬ Q a from fun hQ => hR ((huniq a).mp ⟨hP, hQ⟩ ▸ hRa)]

private lemma unique_of_sum_filter_le_one {α : Type*} [Fintype α] {P : α → Prop}
    [DecidablePred P] {f : α → ℕ}
    (hle : ∑ a ∈ Finset.univ.filter P, f a ≤ 1) {a₁ a₂ : α}
    (hP₁ : P a₁) (hP₂ : P a₂) (h1 : f a₁ = 1) (h2 : f a₂ = 1) : a₁ = a₂ := by
  classical
  by_contra hne
  have hge := Finset.sum_le_sum_of_subset (f := f)
    (show ({a₁, a₂} : Finset α) ⊆ Finset.univ.filter P from fun a ha => by
      rcases Finset.mem_insert.mp ha with rfl | ha2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP₁⟩
      · rw [Finset.mem_singleton.mp ha2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP₂⟩)
  rw [Finset.sum_pair hne, h1, h2] at hge; omega

section GenericFlow

variable {K : Type v} [Fintype V] [Fintype K] [Nonempty K]

/-- Generic path-to-flow construction on any time-expanded network with node time sets `pts`,
transport arc departure/arrival times `tail_t`/`head_t`, and consecutive holding arcs. -/
theorem path_to_ten_flow [DecidableEq V] {I : SNDInstance V K} {T : TimeDiscretisation I}
    (pts : V → Finset ℕ) (tail_t head_t : TransportArc I T → ℕ)
    {o d : V} (hod : o ≠ d) {t_o t_d : ℕ} (hto : t_o ∈ pts o) (htd : t_d ∈ pts d)
    (p : ArrowWalk I.network.AdjHom o d) (hp : p.IsPath)
    (arcOf : V → V → TransportArc I T)
    (hsrc : ∀ u v, (u, v) ∈ walkArcPairs p → (arcOf u v).src = u)
    (hdst : ∀ u v, (u, v) ∈ walkArcPairs p → (arcOf u v).dst = v)
    (htail_mem : ∀ u v, (u, v) ∈ walkArcPairs p → tail_t (arcOf u v) ∈ pts u)
    (hhead_mem : ∀ u v, (u, v) ∈ walkArcPairs p → head_t (arcOf u v) ∈ pts v)
    (ho_le : ∀ w, (o, w) ∈ walkArcPairs p → t_o ≤ tail_t (arcOf o w))
    (hd_le : ∀ u, (u, d) ∈ walkArcPairs p → head_t (arcOf u d) ≤ t_d)
    (hlink : ∀ u v w, (u, v) ∈ walkArcPairs p → (v, w) ∈ walkArcPairs p →
      head_t (arcOf u v) ≤ tail_t (arcOf v w)) :
    ∃ x : TransportArc I T ⊕ ConsecHoldingArc pts → ℕ,
      (∀ e, x e = 0 ∨ x e = 1) ∧
      (∀ b : TransportArc I T,
        x (Sum.inl b) = if (b.src, b.dst) ∈ walkArcPairs p ∧ arcOf b.src b.dst = b
          then 1 else 0) ∧
      (∀ e : ConsecHoldingArc pts, x (Sum.inr e) = 1 → e.node ∈ p.vertices) ∧
      (∀ v : V, ∀ t ∈ pts v,
        (∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.src = v ∧ tail_t b = t),
            (x (Sum.inl b) : ℤ)) +
        (∑ e ∈ Finset.univ.filter (fun e : ConsecHoldingArc pts => e.node = v ∧ e.t₁ = t),
            (x (Sum.inr e) : ℤ)) -
        ((∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.dst = v ∧ head_t b = t),
            (x (Sum.inl b) : ℤ)) +
        (∑ e ∈ Finset.univ.filter (fun e : ConsecHoldingArc pts => e.node = v ∧ e.t₂ = t),
            (x (Sum.inr e) : ℤ))) =
        (if (v, t) = (o, t_o) then (1 : ℤ) else if (v, t) = (d, t_d) then -1 else 0)) ∧
      (∀ v : V,
        ∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.src = v), x (Sum.inl b) ≤ 1) := by
  classical
  let xT : TransportArc I T → ℕ :=
    fun b => if (b.src, b.dst) ∈ walkArcPairs p ∧ arcOf b.src b.dst = b then 1 else 0
  let holdStart : V → ℕ := fun v =>
    if v = o then t_o
    else if h : ∃ u, (u, v) ∈ walkArcPairs p then head_t (arcOf h.choose v) else 0
  let holdEnd : V → ℕ := fun v =>
    if v = d then t_d
    else if h : ∃ w, (v, w) ∈ walkArcPairs p then tail_t (arcOf v h.choose) else 0
  let xH : ConsecHoldingArc pts → ℕ := fun e =>
    if e.node ∈ p.vertices ∧ holdStart e.node ≤ e.t₁ ∧ e.t₂ ≤ holdEnd e.node then 1 else 0
  refine ⟨Sum.elim xT xH, ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · rintro (b | e) <;> dsimp [xT, xH] <;> split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl
  · intro e he; dsimp [xH] at he; split_ifs at he with h; exact h.1
  · intro v t ht
    have hnd_fst := walkArcPairs_nodup_fst hp
    have hnd_snd := walkArcPairs_nodup_snd hp
    have hout_T : ∀ (w : V) (hw : (v, w) ∈ walkArcPairs p),
        (∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.src = v ∧ tail_t b = t),
          (xT b : ℤ)) = if t = tail_t (arcOf v w) then 1 else 0 := fun w hw => by
      have h := sum_filter_unique_indicator (R := fun b : TransportArc I T => tail_t b = t)
        (a₀ := arcOf v w) (P := fun b => b.src = v)
        (Q := fun b => (b.src, b.dst) ∈ walkArcPairs p ∧ arcOf b.src b.dst = b) fun b => by
          refine ⟨?_, ?_⟩
          · rintro ⟨hbs, hmem, heq⟩
            have hmem' : (v, b.dst) ∈ walkArcPairs p := hbs ▸ hmem
            have hdw : b.dst = w := congrArg Prod.snd
              (eq_of_mem_of_nodup_map hnd_fst hmem' hw rfl)
            exact heq.symm.trans (by rw [hbs, hdw])
          · rintro rfl
            exact ⟨hsrc v w hw, by rw [hsrc v w hw, hdst v w hw]; exact hw,
              by rw [hsrc v w hw, hdst v w hw]⟩
      simpa [xT, eq_comm] using h
    have hin_T : ∀ (u : V) (hu : (u, v) ∈ walkArcPairs p),
        (∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.dst = v ∧ head_t b = t),
          (xT b : ℤ)) = if t = head_t (arcOf u v) then 1 else 0 := fun u hu => by
      have h := sum_filter_unique_indicator (R := fun b : TransportArc I T => head_t b = t)
        (a₀ := arcOf u v) (P := fun b => b.dst = v)
        (Q := fun b => (b.src, b.dst) ∈ walkArcPairs p ∧ arcOf b.src b.dst = b) fun b => by
          refine ⟨?_, ?_⟩
          · rintro ⟨hbd, hmem, heq⟩
            have hmem' : (b.src, v) ∈ walkArcPairs p := hbd ▸ hmem
            have hsu : b.src = u := congrArg Prod.fst
              (eq_of_mem_of_nodup_map hnd_snd hmem' hu rfl)
            exact heq.symm.trans (by rw [hsu, hbd])
          · rintro rfl
            exact ⟨hdst u v hu, by rw [hsrc u v hu, hdst u v hu]; exact hu,
              by rw [hsrc u v hu, hdst u v hu]⟩
      simpa [xT, eq_comm] using h
    have hout_T0 : (∀ w, (v, w) ∉ walkArcPairs p) →
        (∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.src = v ∧ tail_t b = t),
          (xT b : ℤ)) = 0 := fun hno =>
      Finset.sum_eq_zero fun b hb => by
        rcases Finset.mem_filter.mp hb with ⟨_, rfl, _⟩; simp [xT, hno b.dst]
    have hin_T0 : (∀ u, (u, v) ∉ walkArcPairs p) →
        (∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.dst = v ∧ head_t b = t),
          (xT b : ℤ)) = 0 := fun hno =>
      Finset.sum_eq_zero fun b hb => by
        rcases Finset.mem_filter.mp hb with ⟨_, rfl, _⟩; simp [xT, hno b.src]
    by_cases hv : v ∈ p.vertices
    · have hH_eq : ∀ s₁ s₂ : ℕ, holdStart v = s₁ → holdEnd v = s₂ →
          s₁ ∈ pts v → s₂ ∈ pts v → s₁ ≤ s₂ →
          (∑ e ∈ Finset.univ.filter (fun e : ConsecHoldingArc pts => e.node = v ∧ e.t₁ = t),
            (xH e : ℤ)) -
          (∑ e ∈ Finset.univ.filter (fun e : ConsecHoldingArc pts => e.node = v ∧ e.t₂ = t),
            (xH e : ℤ)) =
          (if t = s₁ then (1 : ℤ) else 0) - (if t = s₂ then (1 : ℤ) else 0) := by
        intro s₁ s₂ hs₁ hs₂ hm₁ hm₂ hle
        have hcongr1 :
            ∑ e ∈ Finset.univ.filter (fun e : ConsecHoldingArc pts => e.node = v ∧ e.t₁ = t),
              (xH e : ℤ) =
            ∑ e ∈ Finset.univ.filter (fun e : ConsecHoldingArc pts => e.node = v ∧ e.t₁ = t),
              (if e.node = v ∧ s₁ ≤ e.t₁ ∧ e.t₂ ≤ s₂ then (1 : ℤ) else 0) :=
          Finset.sum_congr rfl fun e he => by
            rcases Finset.mem_filter.mp he with ⟨_, rfl, _⟩
            dsimp only [xH]; rw [hs₁, hs₂]; simp only [hv, true_and]; split_ifs <;> rfl
        have hcongr2 :
            ∑ e ∈ Finset.univ.filter (fun e : ConsecHoldingArc pts => e.node = v ∧ e.t₂ = t),
              (xH e : ℤ) =
            ∑ e ∈ Finset.univ.filter (fun e : ConsecHoldingArc pts => e.node = v ∧ e.t₂ = t),
              (if e.node = v ∧ s₁ ≤ e.t₁ ∧ e.t₂ ≤ s₂ then (1 : ℤ) else 0) :=
          Finset.sum_congr rfl fun e he => by
            rcases Finset.mem_filter.mp he with ⟨_, rfl, _⟩
            dsimp only [xH]; rw [hs₁, hs₂]; simp only [hv, true_and]; split_ifs <;> rfl
        rw [hcongr1, hcongr2]
        exact holdingSegment_netOutflow v hm₁ hm₂ hle t ht
      by_cases hvo : v = o
      · subst hvo
        have hexw := (mem_map_fst_walkArcPairs_iff hp).mpr ⟨hv, hod⟩
        have hH := hH_eq t_o (tail_t (arcOf v hexw.choose)) (by simp [holdStart])
          (by simp [holdEnd, hod, hexw]) hto (htail_mem v hexw.choose hexw.choose_spec)
          (ho_le hexw.choose hexw.choose_spec)
        have hTo := hout_T hexw.choose hexw.choose_spec
        have hTi := hin_T0 fun u hu => ((mem_map_snd_walkArcPairs_iff hp).mp ⟨u, hu⟩).2 rfl
        dsimp only [Sum.elim]
        have hrhs : (if (v, t) = (v, t_o) then (1 : ℤ) else if (v, t) = (d, t_d) then -1 else 0) =
            if t = t_o then 1 else 0 := by simp [hod]
        rw [hrhs]; split_ifs at hTo hH ⊢ <;> linarith
      · by_cases hvd : v = d
        · subst hvd
          have hexu := (mem_map_snd_walkArcPairs_iff hp).mpr ⟨hv, Ne.symm hod⟩
          have hH := hH_eq (head_t (arcOf hexu.choose v)) t_d
            (by simp [holdStart, Ne.symm hod, hexu]) (by simp [holdEnd])
            (hhead_mem hexu.choose v hexu.choose_spec) htd (hd_le hexu.choose hexu.choose_spec)
          have hTo := hout_T0 fun w hw => ((mem_map_fst_walkArcPairs_iff hp).mp ⟨w, hw⟩).2 rfl
          have hTi := hin_T hexu.choose hexu.choose_spec
          dsimp only [Sum.elim]
          have hrhs : (if (v, t) = (o, t_o) then (1 : ℤ) else
              if (v, t) = (v, t_d) then -1 else 0) = if t = t_d then -1 else 0 := by
            simp [Ne.symm hod]
          rw [hrhs]; split_ifs at hTi hH ⊢ <;> linarith
        · have hexu := (mem_map_snd_walkArcPairs_iff hp).mpr ⟨hv, hvo⟩
          have hexw := (mem_map_fst_walkArcPairs_iff hp).mpr ⟨hv, hvd⟩
          have hH := hH_eq (head_t (arcOf hexu.choose v)) (tail_t (arcOf v hexw.choose))
            (by simp [holdStart, hvo, hexu]) (by simp [holdEnd, hvd, hexw])
            (hhead_mem hexu.choose v hexu.choose_spec) (htail_mem v hexw.choose hexw.choose_spec)
            (hlink hexu.choose v hexw.choose hexu.choose_spec hexw.choose_spec)
          have hTo := hout_T hexw.choose hexw.choose_spec
          have hTi := hin_T hexu.choose hexu.choose_spec
          dsimp only [Sum.elim]
          have hrhs : (if (v, t) = (o, t_o) then (1 : ℤ) else
              if (v, t) = (d, t_d) then -1 else 0) = 0 := by simp [hvo, hvd]
          rw [hrhs]; split_ifs at hTo hTi hH ⊢ <;> linarith
    · have hvo : v ≠ o := fun h => hv (by
        subst h; rw [ArrowWalk.vertices_eq_cons_map_target_arrows]; exact List.mem_cons_self)
      have hvd : v ≠ d := fun h => hv (by
        subst h; exact List.mem_of_getLast? (ArrowWalk.vertices_getLast? p))
      dsimp only [Sum.elim]
      rw [hout_T0 (fun w hw => hv (mem_vertices_of_mem_walkArcPairs hw).1),
        hin_T0 (fun u hu => hv (mem_vertices_of_mem_walkArcPairs hu).2),
        Finset.sum_eq_zero (fun e he => by
          rcases Finset.mem_filter.mp he with ⟨_, rfl, _⟩; simp [xH, hv]),
        Finset.sum_eq_zero (fun e he => by
          rcases Finset.mem_filter.mp he with ⟨_, rfl, _⟩; simp [xH, hv])]
      simp [hvo, hvd]
  · intro v
    dsimp only [Sum.elim]
    by_cases hexw : ∃ w, (v, w) ∈ walkArcPairs p
    · rcases hexw with ⟨w, hw⟩
      have hnd_fst := walkArcPairs_nodup_fst hp
      have hsum : ∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.src = v), xT b =
          xT (arcOf v w) := by
        rw [Finset.sum_eq_single (arcOf v w)]
        · intro b hb hne
          rcases Finset.mem_filter.mp hb with ⟨_, hbs⟩
          simp [xT, show ¬ ((b.src, b.dst) ∈ walkArcPairs p ∧ arcOf b.src b.dst = b) from by
            rintro ⟨hmem, heq⟩
            have hmem' : (v, b.dst) ∈ walkArcPairs p := hbs ▸ hmem
            have hdw : b.dst = w := congrArg Prod.snd
              (eq_of_mem_of_nodup_map hnd_fst hmem' hw rfl)
            exact hne (heq.symm.trans (by rw [hbs, hdw]))]
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (arcOf v w), hsrc v w hw⟩) hnot
      rw [hsum]; dsimp only [xT]; split_ifs <;> omega
    · rw [Finset.sum_eq_zero fun b hb => by
        rcases Finset.mem_filter.mp hb with ⟨_, rfl⟩
        simp [xT, show (b.src, b.dst) ∉ walkArcPairs p from fun h => hexw ⟨b.dst, h⟩]]
      exact Nat.zero_le 1

/-- Generic flow-to-path extraction on any time-expanded network: a binary unit flow satisfying
flow conservation and the simple-path outgoing-transport bound projects to a simple physical path
whose consecutive transport arcs satisfy `head_t (arcOf u v) ≤ tail_t (arcOf v w)`. -/
theorem ten_flow_to_path [DecidableEq V] {I : SNDInstance V K} {T : TimeDiscretisation I}
    (pts : V → Finset ℕ) (tail_t head_t : TransportArc I T → ℕ)
    {o d : V} (hod : o ≠ d) {t_o t_d : ℕ} (hto : t_o ∈ pts o) (htd : t_d ∈ pts d)
    (x : TransportArc I T ⊕ ConsecHoldingArc pts → ℕ)
    (hbin : ∀ e, x e = 0 ∨ x e = 1)
    (htail_mem : ∀ b : TransportArc I T, x (Sum.inl b) = 1 → tail_t b ∈ pts b.src)
    (hhead_mem : ∀ b : TransportArc I T, x (Sum.inl b) = 1 → head_t b ∈ pts b.dst)
    (hflow : ∀ v : V, ∀ t ∈ pts v,
      (∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.src = v ∧ tail_t b = t),
          (x (Sum.inl b) : ℤ)) +
      (∑ e ∈ Finset.univ.filter (fun e : ConsecHoldingArc pts => e.node = v ∧ e.t₁ = t),
          (x (Sum.inr e) : ℤ)) -
      ((∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.dst = v ∧ head_t b = t),
          (x (Sum.inl b) : ℤ)) +
      (∑ e ∈ Finset.univ.filter (fun e : ConsecHoldingArc pts => e.node = v ∧ e.t₂ = t),
          (x (Sum.inr e) : ℤ))) =
      (if (v, t) = (o, t_o) then (1 : ℤ) else if (v, t) = (d, t_d) then -1 else 0))
    (hsimple : ∀ v : V,
      ∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.src = v), x (Sum.inl b) ≤ 1) :
    ∃ (p : ArrowWalk I.network.AdjHom o d) (arcOf : V → V → TransportArc I T),
      p.IsPath ∧
      (∀ u v, (u, v) ∈ walkArcPairs p →
        (arcOf u v).src = u ∧ (arcOf u v).dst = v ∧ x (Sum.inl (arcOf u v)) = 1) ∧
      (∀ u v w, (u, v) ∈ walkArcPairs p → (v, w) ∈ walkArcPairs p →
        head_t (arcOf u v) ≤ tail_t (arcOf v w)) := by
  classical
  have hsum_subset : ∀ (v : V) (S : Finset ℕ), S ⊆ pts v →
      (∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.src = v ∧ tail_t b ∈ S),
          (x (Sum.inl b) : ℤ)) -
      (∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.dst = v ∧ head_t b ∈ S),
          (x (Sum.inl b) : ℤ)) +
      (∑ e ∈ Finset.univ.filter (fun e : ConsecHoldingArc pts => e.node = v),
          ((if e.t₁ ∈ S then (x (Sum.inr e) : ℤ) else 0) -
            (if e.t₂ ∈ S then (x (Sum.inr e) : ℤ) else 0))) =
      ∑ t ∈ S, (if (v, t) = (o, t_o) then (1 : ℤ) else if (v, t) = (d, t_d) then -1 else 0) := by
    intro v S hS
    have hsum := Finset.sum_congr rfl fun t ht => hflow v t (hS ht)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
    rw [sum_filter_eq_mem S (·.src = v) tail_t (fun b => (x (Sum.inl b) : ℤ)),
      sum_filter_eq_mem S (·.dst = v) head_t (fun b => (x (Sum.inl b) : ℤ)),
      sum_filter_eq_mem S (·.node = v) (·.t₁) (fun e => (x (Sum.inr e) : ℤ)),
      sum_filter_eq_mem S (·.node = v) (·.t₂) (fun e => (x (Sum.inr e) : ℤ))] at hsum
    have hH : ∀ (g : ConsecHoldingArc pts → ℕ),
        ∑ e ∈ Finset.univ.filter (fun e : ConsecHoldingArc pts => e.node = v ∧ g e ∈ S),
          (x (Sum.inr e) : ℤ) =
        ∑ e ∈ Finset.univ.filter (fun e : ConsecHoldingArc pts => e.node = v),
          if g e ∈ S then (x (Sum.inr e) : ℤ) else 0 := fun g => by
      rw [Finset.sum_filter, Finset.sum_filter]
      exact Finset.sum_congr rfl fun e _ => by by_cases hn : e.node = v <;> simp [hn]
    rw [hH (·.t₁), hH (·.t₂)] at hsum
    rw [Finset.sum_sub_distrib]; linarith
  have hphys : ∀ v : V,
      ((∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.src = v),
          x (Sum.inl b) : ℕ) : ℤ) -
      ((∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.dst = v),
          x (Sum.inl b) : ℕ) : ℤ) =
      (if v = o then 1 else 0) - (if v = d then 1 else 0) := by
    intro v
    have hs := hsum_subset v (pts v) (Finset.Subset.refl _)
    have hH0 : ∑ e ∈ Finset.univ.filter (fun e : ConsecHoldingArc pts => e.node = v),
        ((if e.t₁ ∈ pts v then (x (Sum.inr e) : ℤ) else 0) -
          (if e.t₂ ∈ pts v then (x (Sum.inr e) : ℤ) else 0)) = 0 :=
      Finset.sum_eq_zero fun e he => by
        rcases Finset.mem_filter.mp he with ⟨_, rfl⟩; simp [e.t₁_mem, e.t₂_mem]
    have hdrop : ∀ (ep : TransportArc I T → V) (tm : TransportArc I T → ℕ),
        (∀ b, x (Sum.inl b) = 1 → tm b ∈ pts (ep b)) →
        ∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => ep b = v ∧ tm b ∈ pts v),
          (x (Sum.inl b) : ℤ) =
        ∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => ep b = v), (x (Sum.inl b) : ℤ) :=
      fun ep tm htm => Finset.sum_subset
        (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2.1⟩)
        fun b hb hnot => by
          rcases hbin (Sum.inl b) with h0 | h1
          · simp [h0]
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2,
              (Finset.mem_filter.mp hb).2 ▸ htm b h1⟩) hnot
    have hrhs : ∑ t ∈ pts v,
        (if (v, t) = (o, t_o) then (1 : ℤ) else if (v, t) = (d, t_d) then -1 else 0) =
        (if v = o then 1 else 0) - (if v = d then 1 else 0) := by
      by_cases hvo : v = o
      · subst hvo; simp only [hod, ↓reduceIte, sub_zero, Prod.mk.injEq, true_and, false_and]
        rw [Finset.sum_eq_single t_o]
        · simp
        · intro t _ hne; simp [hne]
        · intro h; exact absurd hto h
      · by_cases hvd : v = d
        · subst hvd; simp only [hvo, ↓reduceIte, zero_sub, Prod.mk.injEq, false_and, true_and]
          rw [Finset.sum_eq_single t_d]
          · simp
          · intro t _ hne; simp [hne]
          · intro h; exact absurd htd h
        · simp only [hvo, hvd, ↓reduceIte, sub_self, Prod.mk.injEq, false_and]
          exact Finset.sum_const_zero
    rw [hH0, add_zero, hdrop (·.src) tail_t htail_mem, hdrop (·.dst) head_t hhead_mem, hrhs] at hs
    push_cast; exact hs
  have hout_unique : ∀ {b₁ b₂ : TransportArc I T},
      b₁.src = b₂.src → x (Sum.inl b₁) = 1 → x (Sum.inl b₂) = 1 → b₁ = b₂ :=
    fun hsrc h1 h2 => unique_of_sum_filter_le_one (hsimple _) rfl hsrc.symm h1 h2
  have hin_le_one : ∀ v : V, v ≠ d →
      ∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.dst = v), x (Sum.inl b) ≤ 1 := by
    intro v hvd; have hp := hphys v; have hs := hsimple v
    by_cases hvo : v = o
    · subst hvo; simp only [↓reduceIte, hvd] at hp; omega
    · simp only [hvo, hvd, ↓reduceIte] at hp; omega
  have hin_o_zero : ∀ b : TransportArc I T, b.dst = o → x (Sum.inl b) = 0 := by
    intro b hbo; have hp := hphys o; have hs := hsimple o; simp only [↓reduceIte, hod] at hp
    have h0 : ∑ b' ∈ Finset.univ.filter (fun b' : TransportArc I T => b'.dst = o),
        x (Sum.inl b') = 0 := by omega
    exact Finset.sum_eq_zero_iff.mp h0 b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbo⟩)
  have hin_unique : ∀ {b₁ b₂ : TransportArc I T},
      b₁.dst = b₂.dst → b₁.dst ≠ d → x (Sum.inl b₁) = 1 → x (Sum.inl b₂) = 1 → b₁ = b₂ :=
    fun hdst hnd h1 h2 => unique_of_sum_filter_le_one (hin_le_one _ hnd) rfl hdst.symm h1 h2
  have hex_out_o : ∃ b : TransportArc I T, b.src = o ∧ x (Sum.inl b) = 1 := by
    have hp := hphys o; simp only [↓reduceIte, hod] at hp
    obtain ⟨b, hb, hbp⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.src = o), x (Sum.inl b) ≠ 0 by
        omega)
    exact ⟨b, (Finset.mem_filter.mp hb).2, (hbin (Sum.inl b)).resolve_left hbp⟩
  have hex_out_next : ∀ {v : V} {b_in : TransportArc I T},
      v ≠ d → b_in.dst = v → x (Sum.inl b_in) = 1 →
      ∃ b_out : TransportArc I T, b_out.src = v ∧ x (Sum.inl b_out) = 1 := by
    intro v b_in hvd hdst h1
    have hvo : v ≠ o := fun h => by have := hin_o_zero b_in (hdst.trans h); omega
    have hp := hphys v; simp only [hvo, hvd, ↓reduceIte, sub_self] at hp
    have hin_pos : 1 ≤ ∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.dst = v),
        x (Sum.inl b) :=
      h1 ▸ Finset.single_le_sum (f := fun b => x (Sum.inl b)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ b_in, hdst⟩)
    obtain ⟨b, hb, hbp⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.src = v), x (Sum.inl b) ≠ 0 by
        omega)
    exact ⟨b, (Finset.mem_filter.mp hb).2, (hbin (Sum.inl b)).resolve_left hbp⟩
  have hbuild : ∀ (n : ℕ) (v : V) (q : ArrowWalk I.network.AdjHom o v),
      q.IsPath → d ∉ q.vertices →
      (∀ u w, (u, w) ∈ walkArcPairs q →
        ∃ b : TransportArc I T, b.src = u ∧ b.dst = w ∧ x (Sum.inl b) = 1) →
      (v ≠ o → ∃ b : TransportArc I T, b.dst = v ∧ x (Sum.inl b) = 1) →
      Fintype.card V - q.vertices.length ≤ n →
      ∃ p : ArrowWalk I.network.AdjHom o d, p.IsPath ∧
        ∀ u w, (u, w) ∈ walkArcPairs p →
          ∃ b : TransportArc I T, b.src = u ∧ b.dst = w ∧ x (Sum.inl b) = 1 := by
    intro n; induction n with
    | zero =>
      intro v q hq hdnot _ _ hcard
      have hnd : (d :: q.vertices).Nodup :=
        List.nodup_cons.mpr ⟨hdnot, (ArrowWalk.isPath_def q).mp hq⟩
      have hle := hnd.length_le_card; rw [List.length_cons] at hle; omega
    | succ m ih =>
      intro v q hq hdnot harcs hlast hcard
      have hvd : v ≠ d := fun h => hdnot (h ▸ List.mem_of_getLast? (ArrowWalk.vertices_getLast? q))
      have hex : ∃ b : TransportArc I T, b.src = v ∧ x (Sum.inl b) = 1 := by
        by_cases hvo : v = o
        · subst hvo; exact hex_out_o
        · obtain ⟨b_in, hbd, hb1⟩ := hlast hvo; exact hex_out_next hvd hbd hb1
      obtain ⟨b, hbs, hb1⟩ := hex
      have hcons_isPath : ∀ {w : V} (hw : w ∉ q.vertices) (hadj : I.network.Adj v w),
          (q.cons ⟨hadj⟩).IsPath := fun hw _ => by
        rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, List.concat_eq_append, List.nodup_append]
        refine ⟨(ArrowWalk.isPath_def q).mp hq, List.nodup_singleton _, fun z hz y hy hzy => ?_⟩
        rw [List.mem_singleton.mp hy] at hzy; exact hw (hzy ▸ hz)
      have hcons_arcs : ∀ {w : V} (hbw : b.dst = w) (hadj : I.network.Adj v w),
          ∀ u z, (u, z) ∈ walkArcPairs (q.cons ⟨hadj⟩) →
            ∃ b₀ : TransportArc I T, b₀.src = u ∧ b₀.dst = z ∧ x (Sum.inl b₀) = 1 := by
        intro w hbw _ u z huz
        rw [walkArcPairs_cons, List.mem_append, List.mem_singleton] at huz
        rcases huz with h1 | h2
        · exact harcs u z h1
        · cases h2; exact ⟨b, hbs, hbw, hb1⟩
      by_cases hbd : b.dst = d
      · exact ⟨q.cons ⟨hbs ▸ hbd ▸ b.adj⟩, hcons_isPath hdnot _, hcons_arcs hbd _⟩
      · have hnotmem : b.dst ∉ q.vertices := fun hmem => by
          by_cases hdo : b.dst = o
          · have := hin_o_zero b hdo; omega
          · obtain ⟨u, hu⟩ := (mem_map_snd_walkArcPairs_iff hq).mpr ⟨hmem, hdo⟩
            obtain ⟨b', hb's, hb'd, hb'1⟩ := harcs u b.dst hu
            have hbeq := hin_unique hb'd.symm hbd hb1 hb'1
            have huv : u = v := hb's.symm.trans ((congrArg TransportArc.src hbeq).symm.trans hbs)
            exact ((mem_map_fst_walkArcPairs_iff hq).mp ⟨b.dst, huv ▸ hu⟩).2 rfl
        let q' : ArrowWalk I.network.AdjHom o b.dst := q.cons ⟨hbs ▸ b.adj⟩
        have hdnot' : d ∉ q'.vertices := by
          rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton]
          rintro (h1 | h2)
          · exact hdnot h1
          · exact hbd h2.symm
        have hlen' : q'.vertices.length = q.vertices.length + 1 := by
          rw [ArrowWalk.vertices_cons, List.length_concat]
        exact ih b.dst q' (hcons_isPath hnotmem _) hdnot' (hcons_arcs rfl _)
          (fun _ => ⟨b, rfl, hb1⟩) (by omega)
  obtain ⟨p, hp, harcs⟩ := hbuild (Fintype.card V) o (ArrowWalk.nil o) (ArrowWalk.isPath_nil o)
    (by simp [Ne.symm hod]) (fun _ _ h => by simp at h) (fun h => absurd rfl h) (Nat.sub_le _ _)
  obtain ⟨b_def, _, _⟩ := hex_out_o
  let arcOf : V → V → TransportArc I T := fun u v =>
    if h : ∃ b : TransportArc I T, b.src = u ∧ b.dst = v ∧ x (Sum.inl b) = 1 then h.choose
    else b_def
  have harcSpec : ∀ u v, (u, v) ∈ walkArcPairs p →
      (arcOf u v).src = u ∧ (arcOf u v).dst = v ∧ x (Sum.inl (arcOf u v)) = 1 := fun u v huv => by
    have hex := harcs u v huv; simp only [arcOf, hex, ↓reduceDIte]; exact hex.choose_spec
  refine ⟨p, arcOf, hp, harcSpec, ?_⟩
  intro u v w huv hvw
  obtain ⟨hb₁s, hb₁d, hb₁x⟩ := harcSpec u v huv
  obtain ⟨hb₂s, hb₂d, hb₂x⟩ := harcSpec v w hvw
  let b₁ := arcOf u v; let b₂ := arcOf v w
  have hvo : v ≠ o := ((mem_map_snd_walkArcPairs_iff hp).mp ⟨u, huv⟩).2
  have hvd : v ≠ d := ((mem_map_fst_walkArcPairs_iff hp).mp ⟨w, hvw⟩).2
  let S := (pts v).filter (head_t b₁ ≤ ·)
  have hS := hsum_subset v S (Finset.filter_subset _ _)
  have hTout : ∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.src = v ∧ tail_t b ∈ S),
      (x (Sum.inl b) : ℤ) = if head_t b₁ ≤ tail_t b₂ then 1 else 0 := by
    by_cases hle : head_t b₁ ≤ tail_t b₂
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hle hn), Finset.sum_eq_single b₂]
      · exact_mod_cast hb₂x
      · intro b hb hne
        rcases hbin (Sum.inl b) with h0 | h1
        · simp [h0]
        · exact absurd (hout_unique ((Finset.mem_filter.mp hb).2.1.trans hb₂s.symm) h1 hb₂x) hne
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ b₂, hb₂s,
          Finset.mem_filter.mpr ⟨hb₂s ▸ htail_mem b₂ hb₂x, hle⟩⟩) hnot
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hle)]
      refine Finset.sum_eq_zero fun b hb => ?_
      rcases hbin (Sum.inl b) with h0 | h1
      · simp [h0]
      · have hbeq := hout_unique ((Finset.mem_filter.mp hb).2.1.trans hb₂s.symm) h1 hb₂x
        exact absurd (Finset.mem_filter.mp (hbeq ▸ (Finset.mem_filter.mp hb).2.2)).2 hle
  have hTin : ∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.dst = v ∧ head_t b ∈ S),
      (x (Sum.inl b) : ℤ) = 1 := by
    rw [Finset.sum_eq_single b₁]
    · exact_mod_cast hb₁x
    · intro b hb hne
      rcases hbin (Sum.inl b) with h0 | h1
      · simp [h0]
      · have hbd : b.dst = b₁.dst := (Finset.mem_filter.mp hb).2.1.trans hb₁d.symm
        exact absurd (hin_unique hbd (by rw [hbd, hb₁d]; exact hvd) h1 hb₁x) hne
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ b₁, hb₁d,
        Finset.mem_filter.mpr ⟨hb₁d ▸ hhead_mem b₁ hb₁x, le_rfl⟩⟩) hnot
  have hH_le : ∑ e ∈ Finset.univ.filter (fun e : ConsecHoldingArc pts => e.node = v),
      ((if e.t₁ ∈ S then (x (Sum.inr e) : ℤ) else 0) -
        (if e.t₂ ∈ S then (x (Sum.inr e) : ℤ) else 0)) ≤ 0 :=
    Finset.sum_nonpos fun e he => by
      rcases Finset.mem_filter.mp he with ⟨_, rfl⟩
      by_cases h1 : e.t₁ ∈ S
      · have h2 : e.t₂ ∈ S := Finset.mem_filter.mpr
          ⟨e.t₂_mem, (Finset.mem_filter.mp h1).2.trans e.lt.le⟩
        simp [h1, h2]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_sub]; split_ifs <;> omega
  have hrhs : ∑ t ∈ S,
      (if (v, t) = (o, t_o) then (1 : ℤ) else if (v, t) = (d, t_d) then -1 else 0) = 0 :=
    Finset.sum_eq_zero fun t _ => by simp [hvo, hvd]
  rw [hTout, hTin, hrhs] at hS
  by_contra hlt; rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)] at hS; linarith

private lemma flowCost_path_eq_image_sum [DecidableEq V] {I : SNDInstance V K}
    {T : TimeDiscretisation I}
    (k : K) (p : ArrowWalk I.network.AdjHom (I.origin k) (I.dest k)) (hp : p.IsPath)
    (arcOf : V → V → TransportArc I T) (xT : TransportArc I T → ℕ)
    (harc : ∀ u v, (u, v) ∈ walkArcPairs p →
      (arcOf u v).src = u ∧ (arcOf u v).dst = v ∧ xT (arcOf u v) = 1) :
    ((walkArcPairs p).map (fun a => I.flowCost k a.1 a.2)).sum =
      ∑ b ∈ (walkArcPairs p).toFinset.image (fun a => arcOf a.1 a.2),
        I.flowCost k b.src b.dst * xT b := by
  classical
  have hnd : (walkArcPairs p).Nodup := (walkArcPairs_nodup_fst hp).of_map Prod.fst
  rw [← List.sum_toFinset _ hnd]
  let g : V × V → TransportArc I T := fun a => arcOf a.1 a.2
  have hginj : Set.InjOn g ((walkArcPairs p).toFinset : Set (V × V)) := by
    intro a₁ ha₁ a₂ ha₂ heq
    obtain ⟨hs₁, hd₁, _⟩ := harc a₁.1 a₁.2 (List.mem_toFinset.mp ha₁)
    obtain ⟨hs₂, hd₂, _⟩ := harc a₂.1 a₂.2 (List.mem_toFinset.mp ha₂)
    exact Prod.ext (hs₁.symm.trans ((congrArg TransportArc.src heq).trans hs₂))
      (hd₁.symm.trans ((congrArg TransportArc.dst heq).trans hd₂))
  calc ∑ a ∈ (walkArcPairs p).toFinset, I.flowCost k a.1 a.2
      = ∑ a ∈ (walkArcPairs p).toFinset,
          I.flowCost k (g a).src (g a).dst * xT (g a) := Finset.sum_congr rfl fun a ha => by
        obtain ⟨hs, hd, hx1⟩ := harc a.1 a.2 (List.mem_toFinset.mp ha)
        dsimp only [g]; rw [hs, hd, hx1, mul_one]
    _ = ∑ b ∈ (walkArcPairs p).toFinset.image g, I.flowCost k b.src b.dst * xT b :=
        (Finset.sum_image (f := fun b : TransportArc I T => I.flowCost k b.src b.dst * xT b)
          hginj).symm

/-- Multi-commodity cost bridge for merged solutions: the transport-arc flow induced by a merged
solution achieves vehicle capacity with exact objective equality `obj = S.cost`. -/
theorem merged_solution_obj_eq [DecidableEq V] {I : SNDInstance V K} {T : TimeDiscretisation I}
    (S : SNDSolution I) (h : Consolidation V K → ℕ × ℕ)
    (hInt : ∀ c ∈ S.consolidations, T.IsInterval c.src c.dst (h c).1 (h c).2)
    (hdist : ∀ c₁ ∈ S.consolidations, ∀ c₂ ∈ S.consolidations,
      c₁.src = c₂.src → c₁.dst = c₂.dst → h c₁ = h c₂ → c₁ = c₂)
    (arcOf : K → V → V → TransportArc I T)
    (harcOf : ∀ k u v (huv : (u, v) ∈ walkArcPairs (S.path k)),
      let c := S.consolidationOf k u v huv
      arcOf k u v = ⟨c.src, c.dst, (h c).1, (h c).2,
        S.cons_adj c (S.consolidationOf_spec k u v huv).1,
        hInt c (S.consolidationOf_spec k u v huv).1⟩)
    (xT : K → TransportArc I T → ℕ)
    (hxT : ∀ k b, xT k b = if (b.src, b.dst) ∈ walkArcPairs (S.path k) ∧ arcOf k b.src b.dst = b
      then 1 else 0) :
    let y : TransportArc I T → ℕ :=
      fun b => SNDSolution.ceilDiv (∑ k : K, I.demand k * xT k b) (I.vehCap b.src b.dst)
    (∀ b : TransportArc I T, ∑ k : K, I.demand k * xT k b ≤ I.vehCap b.src b.dst * y b) ∧
    ((∑ k : K, ∑ b : TransportArc I T, I.flowCost k b.src b.dst * xT k b) +
      ∑ b : TransportArc I T, I.vehCost b.src b.dst * y b) = S.cost := by
  classical
  intro y
  refine ⟨fun b => SNDSolution.le_mul_ceilDiv _ (I.vehCap_pos _ _ b.adj), ?_⟩
  rw [SNDSolution.cost_def]
  have hflow_eq : ∀ k : K,
      ∑ b : TransportArc I T, I.flowCost k b.src b.dst * xT k b =
        ((walkArcPairs (S.path k)).map (fun a => I.flowCost k a.1 a.2)).sum := fun k => by
    rw [flowCost_path_eq_image_sum k (S.path k) (S.path_isPath k) (arcOf k) (xT k)
      (fun u v huv => by
        have hsp := S.consolidationOf_spec k u v huv
        have ha := harcOf k u v huv
        have hs : (arcOf k u v).src = u := by rw [ha]; exact hsp.2.1
        have hd : (arcOf k u v).dst = v := by rw [ha]; exact hsp.2.2.1
        exact ⟨hs, hd, by
          rw [hxT, hs, hd]
          exact ite_eq_left_iff.mpr fun hn => absurd ⟨huv, rfl⟩ hn⟩)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun b _ hnot => ?_
    have h0 : xT k b = 0 := by
      rw [hxT]; split_ifs with hc
      · exact absurd (Finset.mem_image.mpr ⟨(b.src, b.dst), List.mem_toFinset.mpr hc.1, hc.2⟩) hnot
      · rfl
    simp [h0]
  have hnonemp : Nonempty (TransportArc I T) := by
    let k₀ : K := Classical.arbitrary K
    have ho_mem : I.origin k₀ ∈ (S.path k₀).vertices := by
      rw [ArrowWalk.vertices_eq_cons_map_target_arrows]; exact List.mem_cons_self
    obtain ⟨z, hpair⟩ :=
      (mem_map_fst_walkArcPairs_iff (S.path_isPath k₀)).mpr ⟨ho_mem, I.origin_ne_dest k₀⟩
    have hc₀ := S.consolidationOf_spec k₀ (I.origin k₀) z hpair
    exact ⟨⟨_, _, _, _, S.cons_adj _ hc₀.1, hInt _ hc₀.1⟩⟩
  let mkB : Consolidation V K → TransportArc I T := fun c =>
    if hc : c ∈ S.consolidations then ⟨c.src, c.dst, (h c).1, (h c).2, S.cons_adj c hc, hInt c hc⟩
    else Classical.choice hnonemp
  have hmkB_inj : Set.InjOn mkB (S.consolidations : Set (Consolidation V K)) := by
    intro c₁ hc₁ c₂ hc₂ heq
    have hc₁' : c₁ ∈ S.consolidations := Finset.mem_coe.mp hc₁
    have hc₂' : c₂ ∈ S.consolidations := Finset.mem_coe.mp hc₂
    simp only [mkB, hc₁', hc₂', ↓reduceDIte] at heq
    exact hdist c₁ hc₁' c₂ hc₂' (congrArg TransportArc.src heq) (congrArg TransportArc.dst heq)
      (Prod.ext (congrArg TransportArc.l heq) (congrArg TransportArc.r heq))
  have hveh_eq : ∑ b : TransportArc I T, I.vehCost b.src b.dst * y b =
      ∑ c ∈ S.consolidations,
        I.vehCost c.src c.dst *
          SNDSolution.ceilDiv (∑ k ∈ c.commodities, I.demand k) (I.vehCap c.src c.dst) := by
    calc ∑ b : TransportArc I T, I.vehCost b.src b.dst * y b
        = ∑ b ∈ S.consolidations.image mkB, I.vehCost b.src b.dst * y b := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun b _ hnot => ?_
          have hzero : ∑ k : K, I.demand k * xT k b = 0 := Finset.sum_eq_zero fun k _ => by
            have hx0 : xT k b = 0 := by
              rw [hxT]; split_ifs with hc
              · exfalso; apply hnot
                have hsp := S.consolidationOf_spec k b.src b.dst hc.1
                refine Finset.mem_image.mpr ⟨S.consolidationOf k b.src b.dst hc.1, hsp.1, ?_⟩
                simp only [mkB, hsp.1, ↓reduceDIte]
                exact (harcOf k b.src b.dst hc.1).symm.trans hc.2
              · rfl
            simp [hx0]
          simp [y, hzero]
      _ = ∑ c ∈ S.consolidations, I.vehCost (mkB c).src (mkB c).dst * y (mkB c) :=
          Finset.sum_image hmkB_inj
      _ = ∑ c ∈ S.consolidations,
            I.vehCost c.src c.dst *
              SNDSolution.ceilDiv (∑ k ∈ c.commodities, I.demand k) (I.vehCap c.src c.dst) := by
          refine Finset.sum_congr rfl fun c hc => ?_
          have hmk : mkB c = ⟨c.src, c.dst, (h c).1, (h c).2, S.cons_adj c hc, hInt c hc⟩ := by
            simp only [mkB, hc, ↓reduceDIte]
          have hdem : ∑ k : K, I.demand k * xT k (mkB c) = ∑ k ∈ c.commodities, I.demand k := by
            rw [← Finset.sum_subset (Finset.subset_univ c.commodities) fun k _ hnot => ?_]
            · refine Finset.sum_congr rfl fun k hk => ?_
              have hp := S.mem_path_of_cons c hc k hk
              have hceq := S.consolidationOf_eq hp hc rfl rfl hk
              have harc : arcOf k (mkB c).src (mkB c).dst = mkB c := by
                rw [hmk]; dsimp only; rw [harcOf k c.src c.dst hp]
                ext
                · exact congrArg Consolidation.src hceq.symm
                · exact congrArg Consolidation.dst hceq.symm
                · exact congrArg (fun c₀ => (h c₀).1) hceq.symm
                · exact congrArg (fun c₀ => (h c₀).2) hceq.symm
              have hmk_s : (mkB c).src = c.src := by rw [hmk]
              have hmk_d : (mkB c).dst = c.dst := by rw [hmk]
              have hx1 : xT k (mkB c) = 1 := by
                rw [hxT]
                exact ite_eq_left_iff.mpr fun hn =>
                  absurd ⟨by rw [hmk_s, hmk_d]; exact hp, harc⟩ hn
              rw [hx1, mul_one]
            · have hx0 : xT k (mkB c) = 0 := by
                rw [hxT]; split_ifs with hcond
                · exfalso; apply hnot
                  have hmk_s : (mkB c).src = c.src := by rw [hmk]
                  have hmk_d : (mkB c).dst = c.dst := by rw [hmk]
                  have hpair : (c.src, c.dst) ∈ walkArcPairs (S.path k) := by
                    rw [← hmk_s, ← hmk_d]; exact hcond.1
                  let c' := S.consolidationOf k c.src c.dst hpair
                  have hsp := S.consolidationOf_spec k c.src c.dst hpair
                  have hbe : (⟨c'.src, c'.dst, (h c').1, (h c').2, S.cons_adj c' hsp.1,
                      hInt c' hsp.1⟩ : TransportArc I T) =
                      ⟨c.src, c.dst, (h c).1, (h c).2, S.cons_adj c hc, hInt c hc⟩ := by
                    have h2 := hcond.2; rw [hmk_s, hmk_d] at h2
                    rw [← harcOf k c.src c.dst hpair, h2, hmk]
                  exact hdist c' hsp.1 c hc (congrArg TransportArc.src hbe)
                    (congrArg TransportArc.dst hbe)
                    (Prod.ext (congrArg TransportArc.l hbe) (congrArg TransportArc.r hbe)) ▸
                    hsp.2.2.2
                · rfl
              simp [hx0]
          dsimp only [y]; rw [hdem, hmk]
  rw [Finset.sum_congr rfl fun k _ => hflow_eq k, hveh_eq]

/-- Multi-commodity solution bridge: consolidating all commodities sharing each chosen transport arc
produces an `SNDSolution` with cost at most the IP objective. -/
theorem xy_to_solution {I : SNDInstance V K} {T : TimeDiscretisation I}
    (xT : K → TransportArc I T → ℕ) (y : TransportArc I T → ℕ)
    (hcap : ∀ b : TransportArc I T, ∑ k : K, I.demand k * xT k b ≤ I.vehCap b.src b.dst * y b)
    (P : ∀ k : K, ArrowWalk I.network.AdjHom (I.origin k) (I.dest k))
    (hP : ∀ k, (P k).IsPath)
    (arcOf : K → V → V → TransportArc I T)
    (harc : ∀ k u v, (u, v) ∈ walkArcPairs (P k) →
      (arcOf k u v).src = u ∧ (arcOf k u v).dst = v ∧ xT k (arcOf k u v) = 1) :
    ∃ (S : SNDSolution I) (h : Consolidation V K → ℕ × ℕ),
      S.path = P ∧
      (∀ c ∈ S.consolidations, ∃ b : TransportArc I T,
        c.src = b.src ∧ c.dst = b.dst ∧ h c = (b.l, b.r) ∧
        ∀ k ∈ c.commodities, (b.src, b.dst) ∈ walkArcPairs (P k) ∧ arcOf k b.src b.dst = b) ∧
      S.cost ≤ (∑ k : K, ∑ b : TransportArc I T, I.flowCost k b.src b.dst * xT k b) +
        ∑ b : TransportArc I T, I.vehCost b.src b.dst * y b := by
  classical
  let comm : TransportArc I T → Finset K := fun b =>
    Finset.univ.filter fun k : K => (b.src, b.dst) ∈ walkArcPairs (P k) ∧ arcOf k b.src b.dst = b
  let mkC : TransportArc I T → Consolidation V K := fun b => ⟨b.src, b.dst, comm b⟩
  let active : Finset (TransportArc I T) := Finset.univ.filter fun b => (comm b).Nonempty
  have hmkC_inj : Set.InjOn mkC (active : Set (TransportArc I T)) := by
    intro b₁ hb₁ b₂ hb₂ heq
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hb₁).2
    have hsrc : b₁.src = b₂.src := congrArg Consolidation.src heq
    have hdst : b₁.dst = b₂.dst := congrArg Consolidation.dst heq
    have hcomm : comm b₁ = comm b₂ := congrArg Consolidation.commodities heq
    have hk₁ := (Finset.mem_filter.mp hk).2
    have hk₂ := (Finset.mem_filter.mp (hcomm ▸ hk)).2
    exact hk₁.2.symm.trans (by rw [hsrc, hdst]; exact hk₂.2)
  let S : SNDSolution I := {
    path := P
    path_isPath := hP
    consolidations := active.image mkC
    cons_adj := fun c hc => by rcases Finset.mem_image.mp hc with ⟨b, _, rfl⟩; exact b.adj
    cons_nonempty := fun c hc => by
      rcases Finset.mem_image.mp hc with ⟨b, hb, rfl⟩; exact (Finset.mem_filter.mp hb).2
    unique_on_path := fun k u v huv => by
      let b := arcOf k u v
      obtain ⟨hbs, hbd, _⟩ := harc k u v huv
      have hk : k ∈ comm b := Finset.mem_filter.mpr
        ⟨Finset.mem_univ k, by rw [hbs, hbd]; exact huv, by rw [hbs, hbd]⟩
      refine ⟨mkC b, ⟨Finset.mem_image.mpr ⟨b,
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, ⟨k, hk⟩⟩, rfl⟩, hbs, hbd, hk⟩, ?_⟩
      rintro c' ⟨hc', hs', hd', hk'⟩
      rcases Finset.mem_image.mp hc' with ⟨b', _, rfl⟩
      dsimp only [mkC] at hs' hd' hk'
      rw [(Finset.mem_filter.mp hk').2.2.symm.trans (by rw [hs', hd'])]
    mem_path_of_cons := fun c hc k hk => by
      rcases Finset.mem_image.mp hc with ⟨b, _, rfl⟩; exact (Finset.mem_filter.mp hk).2.1
  }
  let h : Consolidation V K → ℕ × ℕ := fun c =>
    if hc : ∃ b ∈ active, mkC b = c then (hc.choose.l, hc.choose.r) else (0, 0)
  have hh_mkC : ∀ b ∈ active, h (mkC b) = (b.l, b.r) := fun b hb => by
    have hex : ∃ b' ∈ active, mkC b' = mkC b := ⟨b, hb, rfl⟩
    simp only [h, hex, ↓reduceDIte]; rw [hmkC_inj hex.choose_spec.1 hb hex.choose_spec.2]
  refine ⟨S, h, rfl, ?_, ?_⟩
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨b, hb, rfl⟩
    exact ⟨b, rfl, rfl, hh_mkC b hb, fun k hk => (Finset.mem_filter.mp hk).2⟩
  · rw [SNDSolution.cost_def]
    refine Nat.add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun k _ => ?_
      rw [flowCost_path_eq_image_sum k (P k) (hP k) (arcOf k) (xT k) (harc k)]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    · change ∑ c ∈ active.image mkC, _ ≤ _
      rw [Finset.sum_image hmkC_inj]
      calc ∑ b ∈ active,
            I.vehCost (mkC b).src (mkC b).dst *
              SNDSolution.ceilDiv (∑ k ∈ (mkC b).commodities, I.demand k)
                (I.vehCap (mkC b).src (mkC b).dst)
          ≤ ∑ b ∈ active, I.vehCost b.src b.dst * y b := by
            refine Finset.sum_le_sum fun b _ => Nat.mul_le_mul_left _ ?_
            rw [SNDSolution.ceilDiv_le_iff (I.vehCap_pos _ _ b.adj)]
            calc ∑ k ∈ comm b, I.demand k
                = ∑ k ∈ comm b, I.demand k * xT k b := Finset.sum_congr rfl fun k hk => by
                  rcases (Finset.mem_filter.mp hk).2 with ⟨hpair, harceq⟩
                  have hx1 := (harc k b.src b.dst hpair).2.2
                  rw [harceq] at hx1; rw [hx1, mul_one]
              _ ≤ ∑ k : K, I.demand k * xT k b := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
              _ ≤ I.vehCap b.src b.dst * y b := hcap b
        _ ≤ ∑ b : TransportArc I T, I.vehCost b.src b.dst * y b :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Every commodity in an `SNDSolution` has an outgoing arc from its origin along its path. -/
lemma SNDSolution.exists_arc_from_origin {I : SNDInstance V K} (S : SNDSolution I) (k : K) :
    ∃ z : V, (I.origin k, z) ∈ walkArcPairs (S.path k) := by
  have ho_mem : I.origin k ∈ (S.path k).vertices := by
    rw [ArrowWalk.vertices_eq_cons_map_target_arrows]; exact List.mem_cons_self
  exact (mem_map_fst_walkArcPairs_iff (S.path_isPath k)).mpr ⟨ho_mem, I.origin_ne_dest k⟩

end GenericFlow

end FlowEngine

end Papers.arxiv_2609_39269
