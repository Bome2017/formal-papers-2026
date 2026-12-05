module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Brignall, Michal Opler, Vincent
   Vatter, "Linear clique-width and modular decomposition", arXiv:2602.22089,
   https://arxiv.org/abs/2602.22089. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.ModularDecomposition
public import Papers.arxiv_2602_22089.InflationBounds
public import Papers.arxiv_2602_22089.UniversalQuasiThreshold

/-!
# Modular Decomposition Lifting and Bounded Linear Clique-Width Characterizations

This module formalizes the modular decomposition skeleton uniqueness statement and the main
bounded linear clique-width theorems of Robert Brignall, Michal Opler, and Vincent Vatter,
*Linear clique-width and modular decomposition* (`arXiv:2602.22089v1`):

1. **Modular decomposition skeleton theorem**:
   - `thm_mod_decomp`: every finite simple graph `G` on two or more vertices decomposes as an
     inflation `H.subst Gs` over a unique prime skeleton `H` on two or more vertices with nonempty
     modules `Gs v`, and when `H` has at least four vertices, the modules `Gs v` are also unique
     up to a skeleton graph isomorphism `e : H₁ ≃g H₂`.
2. **Main quantitative obstruction theorem**:
   - `prop_main`: if every prime induced subgraph (on at least two vertices) of `G` has linear
     clique-width at most `m`, and `t, s ≥ 1` satisfy `(m + 2) * (t + s) ≤ G.linearCliqueWidth`,
     then `G` contains `univQTG t` or `univCoQTG s` as an induced subgraph
     (`univQTG t ⊴ G ∨ univCoQTG s ⊴ G`).
3. **Hereditary class lifting theorem**:
   - `thm_primes_bdd_lcw`: a hereditary graph class `𝒞` has bounded linear clique-width if and
     only if its prime members have bounded linear clique-width and `𝒞` contains neither all
     quasi-threshold graphs nor all complements of quasi-threshold graphs.
4. **Cograph specialization**:
   - `thm_bkv`: a hereditary subclass of cographs has bounded linear clique-width if and only if
     it contains neither all quasi-threshold graphs nor all complements of quasi-threshold graphs.

## Main declarations

* `Papers.arxiv_2602_22089.thm_mod_decomp`
* `Papers.arxiv_2602_22089.prop_main`
* `Papers.arxiv_2602_22089.thm_primes_bdd_lcw`
* `Papers.arxiv_2602_22089.thm_bkv`

## Source correspondence

* `lcw-mod-decomp.tex` (`arXiv:2602.22089v1`):
  `\label{thm:bkv}` (Section 1), `\label{thm:primes:bdd:lcw}` (Section 1 & Section 4),
  `\label{thm:mod:decomp}` (Section 3), and `\label{prop:main}` (Section 4).

## Formalization Notes

None.
-/

@[expose] public section

open Function SimpleGraph

namespace Papers.arxiv_2602_22089

universe u

/-! ### Modular decomposition skeleton theorem -/

/-- Modular decomposition theorem: for every finite graph `G` on at
least two vertices, there exists a prime graph `H` on at least two vertices and nonempty graphs
`Gs v` such that `H.subst Gs ≃g G`; moreover, the prime skeleton `H` is unique up to isomorphism,
and when `H` has at least four vertices, the modules `Gs v` are also unique up to a skeleton graph
isomorphism `e : H₁ ≃g H₂`. -/
theorem thm_mod_decomp {V : Type u} [Finite V] (G : SimpleGraph V) (hcard : 2 ≤ Nat.card V) :
    (∃ (I : Type) (_ : Fintype I) (H : SimpleGraph I) (W : I → Type u) (_ : ∀ i, Fintype (W i))
      (Gs : ∀ i, SimpleGraph (W i)),
      2 ≤ Fintype.card I ∧ H.IsPrimeGraph ∧ (∀ i, Nonempty (W i)) ∧ Nonempty (H.subst Gs ≃g G)) ∧
    (∀ {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {H₁ : SimpleGraph I₁} {H₂ : SimpleGraph I₂}
      {W₁ : I₁ → Type*} {W₂ : I₂ → Type*}
      {Gs₁ : ∀ i, SimpleGraph (W₁ i)} {Gs₂ : ∀ j, SimpleGraph (W₂ j)},
      2 ≤ Fintype.card I₁ → H₁.IsPrimeGraph → (∀ i, Nonempty (W₁ i)) → (H₁.subst Gs₁ ≃g G) →
      2 ≤ Fintype.card I₂ → H₂.IsPrimeGraph → (∀ j, Nonempty (W₂ j)) → (H₂.subst Gs₂ ≃g G) →
      Nonempty (H₁ ≃g H₂) ∧
        (4 ≤ Fintype.card I₁ → ∃ e : H₁ ≃g H₂, ∀ i : I₁, Nonempty (Gs₁ i ≃g Gs₂ (e i)))) :=
  ⟨exists_prime_subst_iso hcard,
    fun h1 hp1 hw1 iso1 h2 hp2 hw2 iso2 ↦
      unique_prime_subst_iso h1 hp1 hw1 iso1 h2 hp2 hw2 iso2⟩

/-! ### Structural embedding helpers for prime, complete, and anti-complete inflations -/

private lemma exists_mixed_vertex_of_isPrimeGraph {I : Type*} [Fintype I] {H : SimpleGraph I}
    (h4 : 4 ≤ Fintype.card I) (hprime : H.IsPrimeGraph) {x y : I} (hxy : x ≠ y) :
    ∃ z : I, z ≠ x ∧ z ≠ y ∧ ¬ (H.Adj z x ↔ H.Adj z y) := by
  have hnot_mod : ¬ H.IsModule ({x, y} : Set I) := by
    intro hmod
    rcases hprime hmod with huniv | hsub
    · have hle : Fintype.card I ≤ 2 := by
        classical
        have hsub_fin : (Finset.univ : Finset I) ⊆ {x, y} := by
          intro a _
          have ha : a ∈ ({x, y} : Set I) := huniv ▸ Set.mem_univ a
          simpa using ha
        exact le_trans (Finset.card_le_card hsub_fin) Finset.card_le_two
      omega
    · exact hxy (hsub (by simp) (by simp))
  have hnot_mod' : ∃ z ∉ ({x, y} : Set I), ∃ u ∈ ({x, y} : Set I),
      ∃ v ∈ ({x, y} : Set I), ¬ (H.Adj z u ↔ H.Adj z v) := by
    by_contra! hall
    exact hnot_mod (isModule_iff.mpr fun z hz u v hu hv ↦ hall z hz u hu v hv)
  obtain ⟨z, hz_not, u, hu, v, hv, hiff⟩ := hnot_mod'
  have hzx : z ≠ x := fun h ↦ hz_not (by simp [h])
  have hzy : z ≠ y := fun h ↦ hz_not (by simp [h])
  rcases Set.mem_insert_iff.mp hu with rfl | hu' <;>
    rcases Set.mem_insert_iff.mp hv with rfl | hv'
  · exact (hiff Iff.rfl).elim
  · rw [Set.mem_singleton_iff] at hv'; subst hv'
    exact ⟨z, hzx, hzy, hiff⟩
  · rw [Set.mem_singleton_iff] at hu'; subst hu'
    exact ⟨z, hzx, hzy, fun h ↦ hiff h.symm⟩
  · rw [Set.mem_singleton_iff] at hu' hv'; subst hu'; subst hv'
    exact (hiff Iff.rfl).elim

private lemma subst_univQT_succ_of_triple {I : Type*} {W : I → Type*}
    {H : SimpleGraph I} {Gs : ∀ i, SimpleGraph (W i)}
    {a b z : I} (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b)
    (hza_adj : H.Adj z a) (hzb_no : ¬ H.Adj z b) (hab_no : ¬ H.Adj a b)
    (hz_ne : Nonempty (W z)) {k : ℕ}
    (ea : univQTG (k + 1) ↪g Gs a) (eb : univQTG (k + 1) ↪g Gs b) :
    Nonempty (univQTG (k + 2) ↪g H.subst Gs) := by
  obtain ⟨wz⟩ := hz_ne
  let f : univQTVert (k + 2) → Σ i, W i :=
    Sum.elim (Sum.elim (fun _ ↦ ⟨z, wz⟩) (fun u ↦ ⟨a, ea u⟩)) (fun u ↦ ⟨b, eb u⟩)
  have hinj : Injective f := by
    rintro ((⟨⟩ | u₁) | u₂) ((⟨⟩ | v₁) | v₂) h
    · rfl
    · exact (hza (Sigma.mk.inj_iff.mp h).1).elim
    · exact (hzb (Sigma.mk.inj_iff.mp h).1).elim
    · exact (hza.symm (Sigma.mk.inj_iff.mp h).1).elim
    · exact congrArg (Sum.inl ∘ Sum.inr) (ea.injective (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
    · exact (hab (Sigma.mk.inj_iff.mp h).1).elim
    · exact (hzb.symm (Sigma.mk.inj_iff.mp h).1).elim
    · exact (hab.symm (Sigma.mk.inj_iff.mp h).1).elim
    · exact congrArg Sum.inr (eb.injective (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
  refine ⟨⟨⟨f, hinj⟩, fun {x y} ↦ ?_⟩⟩
  change (H.subst Gs).Adj (f x) (f y) ↔
    (((⊤ : SimpleGraph Unit).join (univQTG (k + 1))) ⊕g (univQTG (k + 1))).Adj x y
  have hbz_no : ¬ H.Adj b z := fun h ↦ hzb_no h.symm
  have hba_no : ¬ H.Adj b a := fun h ↦ hab_no h.symm
  rcases x with (⟨⟩ | u₁) | u₂ <;> rcases y with (⟨⟩ | v₁) | v₂
  · simp [f]
  · simp [f, subst_adj_mk_of_ne hza, hza_adj]
  · simp [f, subst_adj_mk_of_ne hzb, hzb_no]
  · simp [f, subst_adj_mk_of_ne hza.symm, hza_adj.symm]
  · simp [f, subst_adj_mk_same]
  · simp [f, subst_adj_mk_of_ne hab, hab_no]
  · simp [f, subst_adj_mk_of_ne hzb.symm, hbz_no]
  · simp [f, subst_adj_mk_of_ne hab.symm, hba_no]
  · simp [f, subst_adj_mk_same]

private lemma subst_univCoQT_succ_of_triple {I : Type*} {W : I → Type*}
    {H : SimpleGraph I} {Gs : ∀ i, SimpleGraph (W i)}
    {a b z : I} (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b)
    (hzb_adj : H.Adj z b) (hza_no : ¬ H.Adj z a) (hab_adj : H.Adj a b)
    (hz_ne : Nonempty (W z)) {k : ℕ}
    (ea : univCoQTG (k + 1) ↪g Gs a) (eb : univCoQTG (k + 1) ↪g Gs b) :
    Nonempty (univCoQTG (k + 2) ↪g H.subst Gs) := by
  obtain ⟨wz⟩ := hz_ne
  let f : univCoQTVert (k + 2) → Σ i, W i :=
    Sum.elim (Sum.elim (fun _ ↦ ⟨z, wz⟩) (fun u ↦ ⟨a, ea u⟩)) (fun u ↦ ⟨b, eb u⟩)
  have hinj : Injective f := by
    rintro ((⟨⟩ | u₁) | u₂) ((⟨⟩ | v₁) | v₂) h
    · rfl
    · exact (hza (Sigma.mk.inj_iff.mp h).1).elim
    · exact (hzb (Sigma.mk.inj_iff.mp h).1).elim
    · exact (hza.symm (Sigma.mk.inj_iff.mp h).1).elim
    · exact congrArg (Sum.inl ∘ Sum.inr) (ea.injective (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
    · exact (hab (Sigma.mk.inj_iff.mp h).1).elim
    · exact (hzb.symm (Sigma.mk.inj_iff.mp h).1).elim
    · exact (hab.symm (Sigma.mk.inj_iff.mp h).1).elim
    · exact congrArg Sum.inr (eb.injective (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
  refine ⟨⟨⟨f, hinj⟩, fun {x y} ↦ ?_⟩⟩
  change (H.subst Gs).Adj (f x) (f y) ↔
    (((⊤ : SimpleGraph Unit) ⊕g (univCoQTG (k + 1))).join (univCoQTG (k + 1))).Adj x y
  have haz_no : ¬ H.Adj a z := fun h ↦ hza_no h.symm
  rcases x with (⟨⟩ | u₁) | u₂ <;> rcases y with (⟨⟩ | v₁) | v₂
  · simp [f]
  · simp [f, subst_adj_mk_of_ne hza, hza_no]
  · simp [f, subst_adj_mk_of_ne hzb, hzb_adj]
  · simp [f, subst_adj_mk_of_ne hza.symm, haz_no]
  · simp [f, subst_adj_mk_same]
  · simp [f, subst_adj_mk_of_ne hab, hab_adj]
  · simp [f, subst_adj_mk_of_ne hzb.symm, hzb_adj.symm]
  · simp [f, subst_adj_mk_of_ne hab.symm, hab_adj.symm]
  · simp [f, subst_adj_mk_same]

private lemma subst_join_unit_of_pair {I : Type*} {W : I → Type*}
    {H : SimpleGraph I} {Gs : ∀ i, SimpleGraph (W i)}
    {z a : I} (hza : z ≠ a) (hza_adj : H.Adj z a) (hz_ne : Nonempty (W z))
    {U : Type*} {K : SimpleGraph U} (ea : K ↪g Gs a) :
    Nonempty (((⊤ : SimpleGraph Unit).join K) ↪g H.subst Gs) := by
  obtain ⟨wz⟩ := hz_ne
  let f : Unit ⊕ U → Σ i, W i := Sum.elim (fun _ ↦ ⟨z, wz⟩) (fun u ↦ ⟨a, ea u⟩)
  have hinj : Injective f := by
    rintro (⟨⟩ | u₁) (⟨⟩ | u₂) h
    · rfl
    · exact (hza (Sigma.mk.inj_iff.mp h).1).elim
    · exact (hza.symm (Sigma.mk.inj_iff.mp h).1).elim
    · exact congrArg Sum.inr (ea.injective (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
  refine ⟨⟨⟨f, hinj⟩, fun {x y} ↦ ?_⟩⟩
  change (H.subst Gs).Adj (f x) (f y) ↔ ((⊤ : SimpleGraph Unit).join K).Adj x y
  rcases x with ⟨⟩ | u₁ <;> rcases y with ⟨⟩ | u₂
  · simp [f]
  · simp [f, subst_adj_mk_of_ne hza, hza_adj]
  · simp [f, subst_adj_mk_of_ne hza.symm, hza_adj.symm]
  · simp [f, subst_adj_mk_same]

private lemma subst_sum_unit_of_pair {I : Type*} {W : I → Type*}
    {H : SimpleGraph I} {Gs : ∀ i, SimpleGraph (W i)}
    {z a : I} (hza : z ≠ a) (hza_no : ¬ H.Adj z a) (hz_ne : Nonempty (W z))
    {U : Type*} {K : SimpleGraph U} (ea : K ↪g Gs a) :
    Nonempty (((⊤ : SimpleGraph Unit) ⊕g K) ↪g H.subst Gs) := by
  obtain ⟨wz⟩ := hz_ne
  let f : Unit ⊕ U → Σ i, W i := Sum.elim (fun _ ↦ ⟨z, wz⟩) (fun u ↦ ⟨a, ea u⟩)
  have hinj : Injective f := by
    rintro (⟨⟩ | u₁) (⟨⟩ | u₂) h
    · rfl
    · exact (hza (Sigma.mk.inj_iff.mp h).1).elim
    · exact (hza.symm (Sigma.mk.inj_iff.mp h).1).elim
    · exact congrArg Sum.inr (ea.injective (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
  refine ⟨⟨⟨f, hinj⟩, fun {x y} ↦ ?_⟩⟩
  change (H.subst Gs).Adj (f x) (f y) ↔ ((⊤ : SimpleGraph Unit) ⊕g K).Adj x y
  have haz_no : ¬ H.Adj a z := fun h ↦ hza_no h.symm
  rcases x with ⟨⟩ | u₁ <;> rcases y with ⟨⟩ | u₂
  · simp [f]
  · simp [f, subst_adj_mk_of_ne hza, hza_no]
  · simp [f, subst_adj_mk_of_ne hza.symm, haz_no]
  · simp [f, subst_adj_mk_same]

private lemma subst_sum_of_pair {I : Type*} {W : I → Type*}
    {H : SimpleGraph I} {Gs : ∀ i, SimpleGraph (W i)}
    {x y : I} (hxy : x ≠ y) (hxy_no : ¬ H.Adj x y)
    {U₁ U₂ : Type*} {K₁ : SimpleGraph U₁} {K₂ : SimpleGraph U₂}
    (ex : K₁ ↪g Gs x) (ey : K₂ ↪g Gs y) :
    Nonempty ((K₁ ⊕g K₂) ↪g H.subst Gs) := by
  let f : U₁ ⊕ U₂ → Σ i, W i := Sum.elim (fun u ↦ ⟨x, ex u⟩) (fun v ↦ ⟨y, ey v⟩)
  have hinj : Injective f := by
    rintro (u₁ | v₁) (u₂ | v₂) h
    · exact congrArg Sum.inl (ex.injective (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
    · exact (hxy (Sigma.mk.inj_iff.mp h).1).elim
    · exact (hxy.symm (Sigma.mk.inj_iff.mp h).1).elim
    · exact congrArg Sum.inr (ey.injective (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
  refine ⟨⟨⟨f, hinj⟩, fun {a b} ↦ ?_⟩⟩
  change (H.subst Gs).Adj (f a) (f b) ↔ (K₁ ⊕g K₂).Adj a b
  have hyx_no : ¬ H.Adj y x := fun h ↦ hxy_no h.symm
  rcases a with u₁ | v₁ <;> rcases b with u₂ | v₂
  · simp [f, subst_adj_mk_same]
  · simp [f, subst_adj_mk_of_ne hxy, hxy_no]
  · simp [f, subst_adj_mk_of_ne hxy.symm, hyx_no]
  · simp [f, subst_adj_mk_same]

private lemma subst_join_of_pair {I : Type*} {W : I → Type*}
    {H : SimpleGraph I} {Gs : ∀ i, SimpleGraph (W i)}
    {x y : I} (hxy : x ≠ y) (hxy_adj : H.Adj x y)
    {U₁ U₂ : Type*} {K₁ : SimpleGraph U₁} {K₂ : SimpleGraph U₂}
    (ex : K₁ ↪g Gs x) (ey : K₂ ↪g Gs y) :
    Nonempty ((K₁.join K₂) ↪g H.subst Gs) := by
  let f : U₁ ⊕ U₂ → Σ i, W i := Sum.elim (fun u ↦ ⟨x, ex u⟩) (fun v ↦ ⟨y, ey v⟩)
  have hinj : Injective f := by
    rintro (u₁ | v₁) (u₂ | v₂) h
    · exact congrArg Sum.inl (ex.injective (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
    · exact (hxy (Sigma.mk.inj_iff.mp h).1).elim
    · exact (hxy.symm (Sigma.mk.inj_iff.mp h).1).elim
    · exact congrArg Sum.inr (ey.injective (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
  refine ⟨⟨⟨f, hinj⟩, fun {a b} ↦ ?_⟩⟩
  change (H.subst Gs).Adj (f a) (f b) ↔ (K₁.join K₂).Adj a b
  rcases a with u₁ | v₁ <;> rcases b with u₂ | v₂
  · simp [f, subst_adj_mk_same]
  · simp [f, subst_adj_mk_of_ne hxy, hxy_adj]
  · simp [f, subst_adj_mk_of_ne hxy.symm, hxy_adj.symm]
  · simp [f, subst_adj_mk_same]

private lemma walk_fst_eq_of_subst_bot {I : Type*} {W : I → Type*}
    {Gs : ∀ i, SimpleGraph (W i)} {U : Type*} {K : SimpleGraph U}
    (e : K ↪g (⊥ : SimpleGraph I).subst Gs) {u v : U} (p : K.Walk u v) :
    (e u).1 = (e v).1 := by
  induction p with
  | nil => rfl
  | @cons a b c hadj _ ih =>
      have hstep : (e a).1 = (e b).1 := by
        by_contra hne
        have hadj' : ((⊥ : SimpleGraph I).subst Gs).Adj (e a) (e b) := e.map_rel_iff.mpr hadj
        rw [subst_adj_mk_of_ne hne] at hadj'
        exact hadj'
      exact hstep.trans ih

private lemma sigma_mk_eq_self {I : Type*} {W : I → Type*} :
    ∀ (p : Σ i, W i) {i₀ : I} (h : p.1 = i₀), (⟨i₀, h ▸ p.2⟩ : Σ i, W i) = p
  | ⟨_, _⟩, _, rfl => rfl

private lemma fiber_embedding_of_connected_subst_bot {I : Type*}
    {W : I → Type*} {Gs : ∀ i, SimpleGraph (W i)}
    {U : Type*} {K : SimpleGraph U} (hK : K.Connected)
    (e : K ↪g (⊥ : SimpleGraph I).subst Gs) :
    ∃ i : I, Nonempty (K ↪g Gs i) := by
  obtain ⟨u₀⟩ := hK.nonempty
  let i₀ := (e u₀).1
  have hall : ∀ u : U, (e u).1 = i₀ := fun u ↦
    (walk_fst_eq_of_subst_bot e (hK.preconnected u₀ u).some).symm
  let g : U → W i₀ := fun u ↦ hall u ▸ (e u).2
  have hmk : ∀ u : U, (⟨i₀, g u⟩ : Σ i, W i) = e u :=
    fun u ↦ sigma_mk_eq_self (e u) (hall u)
  have hinj : Injective g := fun u v huv ↦ e.injective (by rw [← hmk u, ← hmk v, huv])
  refine ⟨i₀, ⟨⟨⟨g, hinj⟩, fun {u v} ↦ ?_⟩⟩⟩
  change (Gs i₀).Adj (g u) (g v) ↔ K.Adj u v
  have h1 : ((⊥ : SimpleGraph I).subst Gs).Adj ⟨i₀, g u⟩ ⟨i₀, g v⟩ ↔ (Gs i₀).Adj (g u) (g v) :=
    subst_adj_mk_same
  rw [← h1, hmk u, hmk v]
  exact e.map_rel_iff

private lemma fiber_embedding_of_not_connected_subst_top {I : Type*}
    {W : I → Type*} {Gs : ∀ i, SimpleGraph (W i)}
    {U : Type*} [Nonempty U] {K : SimpleGraph U} (hK : ¬ K.Connected)
    (e : K ↪g (⊤ : SimpleGraph I).subst Gs) :
    ∃ i : I, Nonempty (K ↪g Gs i) := by
  have hKc : Kᶜ.Connected := connected_compl_of_not_connected hK
  let eComplSubst : ((⊤ : SimpleGraph I).subst Gs)ᶜ ≃g
      (⊥ : SimpleGraph I).subst (fun i ↦ (Gs i)ᶜ) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := fun {p q} ↦ by
        rcases p with ⟨i, w₁⟩
        rcases q with ⟨j, w₂⟩
        by_cases hij : i = j
        · subst hij
          simp [compl_adj, subst_adj_mk_same]
        · simp [compl_adj, subst_adj_mk_of_ne hij, hij] }
  let eC : Kᶜ ↪g (⊥ : SimpleGraph I).subst (fun i ↦ (Gs i)ᶜ) :=
    eComplSubst.toEmbedding.comp (SimpleGraph.Embedding.complEquiv e)
  obtain ⟨i₀, ⟨fC⟩⟩ := fiber_embedding_of_connected_subst_bot hKc eC
  let f : Kᶜᶜ ↪g (Gs i₀)ᶜᶜ := SimpleGraph.Embedding.complEquiv fC
  have hKcc : Kᶜᶜ = K := compl_compl K
  have hGscc : (Gs i₀)ᶜᶜ = Gs i₀ := compl_compl (Gs i₀)
  refine ⟨i₀, ⟨⟨f.toEmbedding, fun {u v} ↦ ?_⟩⟩⟩
  change (Gs i₀).Adj (f u) (f v) ↔ K.Adj u v
  have hf := f.map_rel_iff (a := u) (b := v)
  simpa only [hKcc, hGscc] using hf

private lemma exists_other_index {I : Type*} [Fintype I] (h2 : 2 ≤ Fintype.card I) (i : I) :
    ∃ j : I, j ≠ i := by
  classical
  have hne : (Finset.univ.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    omega
  obtain ⟨j, hj⟩ := hne
  exact ⟨j, (Finset.mem_erase.mp hj).1⟩

private lemma induce_prime_lcw_le_of_embedding {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (emb : H ↪g G) {m : ℕ}
    (hm : ∀ (S : Set V), 2 ≤ Nat.card ↥S → (G.induce S).IsPrimeGraph →
      (G.induce S).linearCliqueWidth ≤ m) :
    ∀ (T : Set W), 2 ≤ Nat.card ↥T → (H.induce T).IsPrimeGraph →
      (H.induce T).linearCliqueWidth ≤ m := by
  intro T hcardT hprimeT
  let isoRange : H.induce T ≃g G.induce (emb '' T) :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨emb x.1, ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y ↦ ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
          left_inv := fun x ↦ Subtype.ext (emb.injective (Classical.choose_spec
            (⟨x.1, x.2, rfl⟩ : ∃ a ∈ T, emb a = emb x.1)).2)
          right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.2).2 }
      map_rel_iff' := fun {a b} ↦ emb.map_rel_iff }
  have hcardImg : 2 ≤ Nat.card ↥(emb '' T) := by
    rwa [← Nat.card_congr isoRange.toEquiv]
  have hprimeImg : (G.induce (emb '' T)).IsPrimeGraph :=
    isoRange.isPrimeGraph_iff.mp hprimeT
  exact isoRange.linearCliqueWidth_eq.trans_le (hm (emb '' T) hcardImg hprimeImg)

private lemma quotient_lcw_le_of_firstStage {V I : Type*} [Finite V] [Fintype I]
    {G : SimpleGraph V} {P : I → Set V} (h2 : 2 ≤ Fintype.card I)
    (hP : G.IsModularPartition P)
    (hstage : (G.modularQuotient P = ⊥ ∧ ∀ i : I, (G.induce (P i)).Connected) ∨
      (G.modularQuotient P = ⊤ ∧ ∀ i : I, (G.induce (P i))ᶜ.Connected) ∨
      ((G.modularQuotient P).IsPrimeGraph ∧ 4 ≤ Fintype.card I))
    {m : ℕ} (hm2 : 2 ≤ m)
    (hm : ∀ (S : Set V), 2 ≤ Nat.card ↥S → (G.induce S).IsPrimeGraph →
      (G.induce S).linearCliqueWidth ≤ m) :
    (G.modularQuotient P).linearCliqueWidth ≤ m := by
  rcases hstage with ⟨hbot, _⟩ | ⟨htop, _⟩ | ⟨hprime, _⟩
  · rw [hbot]
    exact linearCliqueWidth_bot_le.trans (by omega)
  · rw [htop]
    exact linearCliqueWidth_top_le.trans hm2
  · obtain ⟨embQ⟩ := hP.nonempty_quotient_embedding
    have hU : (G.modularQuotient P).induce (Set.univ : Set I) ≃g G.modularQuotient P :=
      { toEquiv := Equiv.Set.univ I
        map_rel_iff' := Iff.rfl }
    have hcardU : 2 ≤ Nat.card ↥(Set.univ : Set I) := by
      rw [Nat.card_congr (Equiv.Set.univ I), Nat.card_eq_fintype_card]
      exact h2
    have hprimeU : ((G.modularQuotient P).induce (Set.univ : Set I)).IsPrimeGraph :=
      hU.isPrimeGraph_iff.mpr hprime
    exact hU.symm.linearCliqueWidth_eq.trans_le
      (induce_prime_lcw_le_of_embedding embQ hm Set.univ hcardU hprimeU)

/-! ### Section 4: Main quantitative obstruction proposition -/

private lemma prop_main_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Finite V] {G : SimpleGraph V} {m t s : ℕ},
      Nat.card V = n →
      (∀ (S : Set V), 2 ≤ Nat.card ↥S → (G.induce S).IsPrimeGraph →
        (G.induce S).linearCliqueWidth ≤ m) →
      1 ≤ t → 1 ≤ s → (m + 2) * (t + s) ≤ G.linearCliqueWidth →
      Nonempty (univQTG t ↪g G) ∨ Nonempty (univCoQTG s ↪g G) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G m t s hcard hm ht hs hlcw
    classical
    let _ : Fintype V := Fintype.ofFinite V
    -- Step 1: m ≥ 2 and G has at least 2 vertices.
    have hm2 : 2 ≤ m := by
      by_contra hlt2
      have hno_adj : ∀ u v : V, ¬ G.Adj u v := by
        intro u v hadj
        have hne : u ≠ v := G.ne_of_adj hadj
        let S : Set V := {u, v}
        have hncardS : S.ncard = 2 := Set.ncard_pair hne
        have hcardS : Nat.card ↥S = 2 := by
          rw [Nat.card_coe_set_eq, hncardS]
        have hpS : (G.induce S).IsPrimeGraph :=
          isPrimeGraph_of_ncard_le_two (by
            rw [Set.ncard_univ, hcardS])
        have h2le : 2 ≤ (G.induce S).linearCliqueWidth :=
          two_le_linearCliqueWidth_of_adj (u := ⟨u, by simp [S]⟩) (v := ⟨v, by simp [S]⟩) hadj
        have hle_m := hm S (by omega) hpS
        omega
      have hGbot : G = ⊥ := by ext u v; simp [hno_adj u v]
      rw [hGbot] at hlcw
      have hbot_le : (⊥ : SimpleGraph V).linearCliqueWidth ≤ 1 := linearCliqueWidth_bot_le
      have hbound : 4 ≤ (m + 2) * (t + s) := by nlinarith
      omega
    have hcard2 : 2 ≤ Nat.card V := by
      by_contra hlt2
      have hle_card : G.linearCliqueWidth ≤ Nat.card V := linearCliqueWidth_le_card G
      have hbound : 8 ≤ (m + 2) * (t + s) := by nlinarith
      omega
    have hneV : Nonempty V := by
      rw [Nat.card_eq_fintype_card] at hcard2
      exact Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀⟩ := hneV
    -- Step 2: Small cases t ≤ 2 or s ≤ 2.
    by_cases ht1 : t = 1
    · subst ht1
      refine Or.inl ⟨⟨⟨fun _ ↦ v₀, ?_⟩, fun {a b} ↦ ?_⟩⟩
      · intro a b _
        let a' : Unit := a
        let b' : Unit := b
        exact Subsingleton.elim a' b'
      · let a' : Unit := a
        let b' : Unit := b
        change G.Adj v₀ v₀ ↔ (⊤ : SimpleGraph Unit).Adj a' b'
        cases a'; cases b'; simp
    by_cases hs1 : s = 1
    · subst hs1
      refine Or.inr ⟨⟨⟨fun _ ↦ v₀, ?_⟩, fun {a b} ↦ ?_⟩⟩
      · intro a b _
        let a' : Unit := a
        let b' : Unit := b
        exact Subsingleton.elim a' b'
      · let a' : Unit := a
        let b' : Unit := b
        change G.Adj v₀ v₀ ↔ (⊤ : SimpleGraph Unit).Adj a' b'
        cases a'; cases b'; simp
    by_cases ht2 : t = 2
    · subst ht2
      have hnot_free : ¬ G.IsInducedSubgraphFree (pathGraph 3)ᶜ := by
        intro hfree
        have hle2 := linearCliqueWidth_le_two_of_isInducedSubgraphFree_compl_pathGraph3 hfree
        have hbound : 12 ≤ (m + 2) * (2 + s) := by nlinarith
        omega
      rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at hnot_free
      obtain ⟨eP3c⟩ := hnot_free
      exact Or.inl ⟨eP3c.comp univQT_two_iso.toEmbedding⟩
    by_cases hs2 : s = 2
    · subst hs2
      have hnot_free : ¬ G.IsInducedSubgraphFree (pathGraph 3) := by
        intro hfree
        have hle3 := linearCliqueWidth_le_three_of_isInducedSubgraphFree_pathGraph3 hfree
        have hbound : 12 ≤ (m + 2) * (t + 2) := by nlinarith
        omega
      rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at hnot_free
      obtain ⟨eP3⟩ := hnot_free
      exact Or.inr ⟨eP3.comp univCoQT_two_iso.toEmbedding⟩
    -- Now t ≥ 3 and s ≥ 3.
    have ht3 : 3 ≤ t := by omega
    have hs3 : 3 ≤ s := by omega
    rcases Nat.exists_eq_add_of_le' ht3 with ⟨kt, rfl⟩
    rcases Nat.exists_eq_add_of_le' hs3 with ⟨ks, rfl⟩
    -- t = kt + 3 = (kt + 1) + 2, s = ks + 3 = (ks + 1) + 2.
    -- Step 3: First-stage modular decomposition of G.
    obtain ⟨I, instI, P, hI2, hP, hstage, hlt_parts⟩ := exists_firstStage_modularDecomp hcard2
    let H := G.modularQuotient P
    let Gs : ∀ i : I, SimpleGraph ↥(P i) := fun i ↦ G.induce (P i)
    let isoG : H.subst Gs ≃g G := hP.substIso
    have hlcw_subst : (H.subst Gs).linearCliqueWidth = G.linearCliqueWidth :=
      isoG.linearCliqueWidth_eq
    have hH_le_m : H.linearCliqueWidth ≤ m :=
      quotient_lcw_le_of_firstStage hI2 hP hstage hm2 hm
    have hm_part : ∀ (i : I) (S : Set ↥(P i)), 2 ≤ Nat.card ↥S →
        ((Gs i).induce S).IsPrimeGraph → ((Gs i).induce S).linearCliqueWidth ≤ m :=
      fun i ↦ induce_prime_lcw_le_of_embedding (SimpleGraph.Embedding.induce (P i)) hm
    have hlt_i : ∀ i : I, Nat.card ↥(P i) < n := fun i ↦ hcard ▸ hlt_parts i
    -- Choose x maximizing lcw(Gs i).
    have hunivI : (Finset.univ : Finset I).Nonempty := by
      rw [← Finset.card_pos, Finset.card_univ]; omega
    obtain ⟨x, _, hx_max⟩ :=
      Finset.exists_max_image Finset.univ (fun i ↦ (Gs i).linearCliqueWidth) hunivI
    by_cases hxeq : (Gs x).linearCliqueWidth = G.linearCliqueWidth
    · rcases ih _ (hlt_i x) rfl (hm_part x) (by omega) (by omega) (hxeq.symm ▸ hlcw) with
        hQ | hCoQ
      · obtain ⟨eQ⟩ := hQ
        exact Or.inl ⟨(SimpleGraph.Embedding.induce (P x)).comp eQ⟩
      · obtain ⟨eCoQ⟩ := hCoQ
        exact Or.inr ⟨(SimpleGraph.Embedding.induce (P x)).comp eCoQ⟩
    -- Otherwise, prop_lcw_two_modules gives distinct x' ≠ y' with large lcw; in particular y ≠ x.
    have hnot_eq : ¬ ∃ z : I, (Gs z).linearCliqueWidth = (H.subst Gs).linearCliqueWidth := by
      rintro ⟨z, hz⟩
      have hzx_le : (Gs z).linearCliqueWidth ≤ (Gs x).linearCliqueWidth :=
        hx_max z (Finset.mem_univ z)
      have hxz_le : (Gs x).linearCliqueWidth ≤ (H.subst Gs).linearCliqueWidth :=
        (SimpleGraph.Embedding.substFiber H Gs x).linearCliqueWidth_le
      exact hxeq (le_antisymm (hxz_le.trans_eq hlcw_subst) (hlcw_subst ▸ hz ▸ hzx_le))
    rcases (prop_lcw_two_modules hI2 Gs).resolve_left hnot_eq with ⟨a₀, b₀, hab₀, ha₀_ge, hb₀_ge⟩
    obtain ⟨y, hyx, hy_ge⟩ : ∃ y : I, y ≠ x ∧
        G.linearCliqueWidth - m - 1 ≤ (Gs y).linearCliqueWidth := by
      by_cases hax : a₀ = x
      · refine ⟨b₀, hax ▸ hab₀.symm, ?_⟩
        rw [hlcw_subst] at hb₀_ge; omega
      · refine ⟨a₀, hax, ?_⟩
        rw [hlcw_subst] at ha₀_ge; omega
    have hx_ge : G.linearCliqueWidth - m - 1 ≤ (Gs x).linearCliqueWidth :=
      hy_ge.trans (hx_max y (Finset.mem_univ y))
    have hbound_sub1 : (m + 2) * ((kt + 2) + (ks + 3)) ≤ G.linearCliqueWidth - m - 1 := by
      have : (m + 2) * ((kt + 3) + (ks + 3)) = (m + 2) * ((kt + 2) + (ks + 3)) + m + 2 := by ring
      omega
    have hbound_sub2 : (m + 2) * ((kt + 3) + (ks + 2)) ≤ G.linearCliqueWidth - m - 1 := by
      have : (m + 2) * ((kt + 3) + (ks + 3)) = (m + 2) * ((kt + 3) + (ks + 2)) + m + 2 := by ring
      omega
    -- Apply IH to Gs x and Gs y at (t - 1, s) and (t, s - 1).
    rcases ih _ (hlt_i x) rfl (hm_part x) (by omega) (by omega) (hbound_sub1.trans hx_ge) with
      hQx | hCoQs_x
    swap
    · obtain ⟨eCoQs_x⟩ := hCoQs_x
      exact Or.inr ⟨(SimpleGraph.Embedding.induce (P x)).comp eCoQs_x⟩
    obtain ⟨eQx⟩ := hQx
    rcases ih _ (hlt_i x) rfl (hm_part x) (by omega) (by omega) (hbound_sub2.trans hx_ge) with
      hQt_x | hCoQx
    · obtain ⟨eQt_x⟩ := hQt_x
      exact Or.inl ⟨(SimpleGraph.Embedding.induce (P x)).comp eQt_x⟩
    obtain ⟨eCoQx⟩ := hCoQx
    rcases ih _ (hlt_i y) rfl (hm_part y) (by omega) (by omega) (hbound_sub1.trans hy_ge) with
      hQy | hCoQs_y
    swap
    · obtain ⟨eCoQs_y⟩ := hCoQs_y
      exact Or.inr ⟨(SimpleGraph.Embedding.induce (P y)).comp eCoQs_y⟩
    obtain ⟨eQy⟩ := hQy
    rcases ih _ (hlt_i y) rfl (hm_part y) (by omega) (by omega) (hbound_sub2.trans hy_ge) with
      hQt_y | hCoQy
    · obtain ⟨eQt_y⟩ := hQt_y
      exact Or.inl ⟨(SimpleGraph.Embedding.induce (P y)).comp eQt_y⟩
    obtain ⟨eCoQy⟩ := hCoQy
    -- Now both Gs x and Gs y contain Q_{t-1} and \overline{Q}_{s-1}.
    have hne_parts : ∀ i : I, Nonempty ↥(P i) := fun i ↦ (hP.nonempty i).to_subtype
    rcases hstage with ⟨hH_bot, hconn_fib⟩ | ⟨hH_top, hconnC_fib⟩ | ⟨hH_prime, hI4⟩
    · -- Case 2: H = ⊥ (anti-complete).
      have hsup_ge : G.linearCliqueWidth - 1 ≤
          Finset.univ.sup (fun i : I ↦ (Gs i).linearCliqueWidth) := by
        have hcomp := prop_lcw_inflation_comp H (Or.inr hH_bot) Gs
        rw [hlcw_subst] at hcomp; omega
      obtain ⟨im, him_mem, him_sup⟩ :=
        Finset.exists_mem_eq_sup Finset.univ hunivI (fun i : I ↦ (Gs i).linearCliqueWidth)
      have hx_ge_comp : G.linearCliqueWidth - 1 ≤ (Gs x).linearCliqueWidth := by
        have hle1 : Finset.univ.sup (fun i : I ↦ (Gs i).linearCliqueWidth) ≤
            (Gs x).linearCliqueWidth := by
          rw [him_sup]; exact hx_max im him_mem
        omega
      have hcard_x2 : 2 ≤ Nat.card ↥(P x) := by
        by_contra hlt2
        have hle_card : (Gs x).linearCliqueWidth ≤ Nat.card ↥(P x) :=
          linearCliqueWidth_le_card (Gs x)
        have hbound : 24 ≤ (m + 2) * ((kt + 3) + (ks + 3)) := by nlinarith
        omega
      obtain ⟨I', instI', P', hI'2, hP', hstage', hlt_parts'⟩ :=
        exists_firstStage_modularDecomp (G := Gs x) hcard_x2
      let H' := (Gs x).modularQuotient P'
      let Gs' : ∀ a : I', SimpleGraph ↥(P' a) := fun a ↦ (Gs x).induce (P' a)
      let isoGx : H'.subst Gs' ≃g Gs x := hP'.substIso
      have hne_parts' : ∀ a : I', Nonempty ↥(P' a) := fun a ↦ (hP'.nonempty a).to_subtype
      have hxy_no : ¬ H.Adj x y := by simp [H, hH_bot]
      rcases hstage' with ⟨hH'_bot, _⟩ | ⟨hH'_top, _⟩ | ⟨hH'_prime, hI'4⟩
      · -- Impossible since Gs x is connected while H' = ⊥ on ≥ 2 nonempty parts!
        exfalso
        obtain ⟨a₁⟩ : Nonempty I' := Fintype.card_pos_iff.mp (by omega)
        obtain ⟨a₂, ha21⟩ := exists_other_index hI'2 a₁
        obtain ⟨w₁⟩ := hne_parts' a₁
        obtain ⟨w₂⟩ := hne_parts' a₂
        have hconn_subst : ((⊥ : SimpleGraph I').subst Gs').Connected := by
          have hc : (((Gs x).modularQuotient P').subst Gs').Connected :=
            isoGx.connected_iff.mpr (hconn_fib x)
          rwa [hH'_bot] at hc
        obtain ⟨p⟩ := hconn_subst.preconnected ⟨a₁, w₁⟩ ⟨a₂, w₂⟩
        have heq_a : a₁ = a₂ :=
          walk_fst_eq_of_subst_bot (SimpleGraph.Embedding.refl) p
        exact ha21 heq_a.symm
      · -- Subcase 2a: H' = ⊤ (Gs x is a complete join of co-components).
        have hdisc_Q : ¬ (univQTG (kt + 2)).Connected := not_connected_univQT (by omega)
        have : Nonempty (univQTVert (kt + 2)) := nonempty_univQTVert (by omega)
        let eQx_top : univQTG (kt + 2) ↪g (⊤ : SimpleGraph I').subst Gs' := by
          have e0 : univQTG (kt + 2) ↪g ((Gs x).modularQuotient P').subst Gs' :=
            isoGx.symm.toEmbedding.comp eQx
          rwa [hH'_top] at e0
        obtain ⟨a₁, ⟨ea₁⟩⟩ := fiber_embedding_of_not_connected_subst_top hdisc_Q eQx_top
        obtain ⟨a₂, ha21⟩ := exists_other_index hI'2 a₁
        have hadj_a : H'.Adj a₂ a₁ := by simp [H', hH'_top, ha21]
        obtain ⟨eJoin_subst⟩ := subst_join_unit_of_pair ha21 hadj_a (hne_parts' a₂) ea₁
        let eJoin_x : ((⊤ : SimpleGraph Unit).join (univQTG (kt + 2))) ↪g Gs x :=
          isoGx.toEmbedding.comp eJoin_subst
        obtain ⟨eQt_subst⟩ := subst_sum_of_pair hyx.symm hxy_no eJoin_x eQy
        exact Or.inl ⟨isoG.toEmbedding.comp eQt_subst⟩
      · -- Subcase 2b: H' is prime on ≥ 4 vertices.
        have hlcw_Gx : (H'.subst Gs').linearCliqueWidth = (Gs x).linearCliqueWidth :=
          isoGx.linearCliqueWidth_eq
        have hlt_a : ∀ a : I', Nat.card ↥(P' a) < n :=
          fun a ↦ lt_trans (hlt_parts' a) (hlt_i x)
        have hm_part' : ∀ (a : I') (S : Set ↥(P' a)), 2 ≤ Nat.card ↥S →
            ((Gs' a).induce S).IsPrimeGraph → ((Gs' a).induce S).linearCliqueWidth ≤ m :=
          fun a ↦ induce_prime_lcw_le_of_embedding
            ((SimpleGraph.Embedding.induce (P x)).comp (SimpleGraph.Embedding.induce (P' a))) hm
        have hH'_le_m : H'.linearCliqueWidth ≤ m := by
          obtain ⟨embQ'⟩ := hP'.nonempty_quotient_embedding
          have hU' : H'.induce (Set.univ : Set I') ≃g H' :=
            { toEquiv := Equiv.Set.univ I', map_rel_iff' := Iff.rfl }
          have hcardU' : 2 ≤ Nat.card ↥(Set.univ : Set I') := by
            rw [Nat.card_congr (Equiv.Set.univ I'), Nat.card_eq_fintype_card]; omega
          exact hU'.symm.linearCliqueWidth_eq.trans_le
            (induce_prime_lcw_le_of_embedding
              ((SimpleGraph.Embedding.induce (P x)).comp embQ') hm
              Set.univ hcardU' (hU'.isPrimeGraph_iff.mpr hH'_prime))
        rcases prop_lcw_two_modules hI'2 Gs' with ⟨a, ha_eq⟩ | ⟨a, b, hab, ha_ge, hb_ge⟩
        · -- Sub-subcase: lcw(Gs' a) = lcw(Gs x) ≥ (m + 2)(t + s) - 1 ≥ (m + 2)(t - 1 + s).
          have ha_bound : (m + 2) * ((kt + 2) + (ks + 3)) ≤ (Gs' a).linearCliqueWidth := by
            rw [ha_eq, hlcw_Gx]
            have : (m + 2) * ((kt + 3) + (ks + 3)) =
                (m + 2) * ((kt + 2) + (ks + 3)) + m + 2 := by ring
            omega
          rcases ih _ (hlt_a a) rfl (hm_part' a) (by omega) (by omega) ha_bound with
            hQa | hCoQs_a
          swap
          · obtain ⟨eCoQs_a⟩ := hCoQs_a
            exact Or.inr ⟨(SimpleGraph.Embedding.induce (P x)).comp
              ((SimpleGraph.Embedding.induce (P' a)).comp eCoQs_a)⟩
          obtain ⟨eQa⟩ := hQa
          have h3_I' : 3 ≤ Nat.card I' := by rw [Nat.card_eq_fintype_card]; omega
          obtain ⟨c, hca_adj⟩ := hH'_prime.exists_adj_of_three_le h3_I' a
          have hca_ne : c ≠ a := (H'.ne_of_adj hca_adj).symm
          obtain ⟨eJoin_subst⟩ :=
            subst_join_unit_of_pair hca_ne hca_adj.symm (hne_parts' c) eQa
          let eJoin_x : ((⊤ : SimpleGraph Unit).join (univQTG (kt + 2))) ↪g Gs x :=
            isoGx.toEmbedding.comp eJoin_subst
          obtain ⟨eQt_subst⟩ := subst_sum_of_pair hyx.symm hxy_no eJoin_x eQy
          exact Or.inl ⟨isoG.toEmbedding.comp eQt_subst⟩
        · -- Sub-subcase: two modules a ≠ b in H' with lcw ≥ lcw(Gs x) - m - 1 ≥ (m + 2)(t + s - 1).
          have ha_bound : (m + 2) * ((kt + 2) + (ks + 3)) ≤ (Gs' a).linearCliqueWidth := by
            rw [hlcw_Gx] at ha_ge
            have : (m + 2) * ((kt + 3) + (ks + 3)) =
                (m + 2) * ((kt + 2) + (ks + 3)) + m + 2 := by ring
            omega
          have hb_bound : (m + 2) * ((kt + 2) + (ks + 3)) ≤ (Gs' b).linearCliqueWidth := by
            rw [hlcw_Gx] at hb_ge
            have : (m + 2) * ((kt + 3) + (ks + 3)) =
                (m + 2) * ((kt + 2) + (ks + 3)) + m + 2 := by ring
            omega
          rcases ih _ (hlt_a a) rfl (hm_part' a) (by omega) (by omega) ha_bound with
            hQa | hCoQs_a
          swap
          · obtain ⟨eCoQs_a⟩ := hCoQs_a
            exact Or.inr ⟨(SimpleGraph.Embedding.induce (P x)).comp
              ((SimpleGraph.Embedding.induce (P' a)).comp eCoQs_a)⟩
          obtain ⟨eQa⟩ := hQa
          rcases ih _ (hlt_a b) rfl (hm_part' b) (by omega) (by omega) hb_bound with
            hQb | hCoQs_b
          swap
          · obtain ⟨eCoQs_b⟩ := hCoQs_b
            exact Or.inr ⟨(SimpleGraph.Embedding.induce (P x)).comp
              ((SimpleGraph.Embedding.induce (P' b)).comp eCoQs_b)⟩
          obtain ⟨eQb⟩ := hQb
          obtain ⟨c, hca_ne, hcb_ne, hmix⟩ :=
            exists_mixed_vertex_of_isPrimeGraph hI'4 hH'_prime hab
          by_cases hca_adj : H'.Adj c a
          · obtain ⟨eJoin_subst⟩ := subst_join_unit_of_pair hca_ne hca_adj (hne_parts' c) eQa
            let eJoin_x := isoGx.toEmbedding.comp eJoin_subst
            obtain ⟨eQt_subst⟩ := subst_sum_of_pair hyx.symm hxy_no eJoin_x eQy
            exact Or.inl ⟨isoG.toEmbedding.comp eQt_subst⟩
          · have hcb_adj : H'.Adj c b := by tauto
            obtain ⟨eJoin_subst⟩ := subst_join_unit_of_pair hcb_ne hcb_adj (hne_parts' c) eQb
            let eJoin_x := isoGx.toEmbedding.comp eJoin_subst
            obtain ⟨eQt_subst⟩ := subst_sum_of_pair hyx.symm hxy_no eJoin_x eQy
            exact Or.inl ⟨isoG.toEmbedding.comp eQt_subst⟩
    · -- Case 3: H = ⊤ (complete).
      have hsup_ge : G.linearCliqueWidth - 1 ≤
          Finset.univ.sup (fun i : I ↦ (Gs i).linearCliqueWidth) := by
        have hcomp := prop_lcw_inflation_comp H (Or.inl hH_top) Gs
        rw [hlcw_subst] at hcomp; omega
      obtain ⟨im, him_mem, him_sup⟩ :=
        Finset.exists_mem_eq_sup Finset.univ hunivI (fun i : I ↦ (Gs i).linearCliqueWidth)
      have hx_ge_comp : G.linearCliqueWidth - 1 ≤ (Gs x).linearCliqueWidth := by
        have hle1 : Finset.univ.sup (fun i : I ↦ (Gs i).linearCliqueWidth) ≤
            (Gs x).linearCliqueWidth := by
          rw [him_sup]; exact hx_max im him_mem
        omega
      have hcard_x2 : 2 ≤ Nat.card ↥(P x) := by
        by_contra hlt2
        have hle_card : (Gs x).linearCliqueWidth ≤ Nat.card ↥(P x) :=
          linearCliqueWidth_le_card (Gs x)
        have hbound : 24 ≤ (m + 2) * ((kt + 3) + (ks + 3)) := by nlinarith
        omega
      obtain ⟨I', instI', P', hI'2, hP', hstage', hlt_parts'⟩ :=
        exists_firstStage_modularDecomp (G := Gs x) hcard_x2
      let H' := (Gs x).modularQuotient P'
      let Gs' : ∀ a : I', SimpleGraph ↥(P' a) := fun a ↦ (Gs x).induce (P' a)
      let isoGx : H'.subst Gs' ≃g Gs x := hP'.substIso
      have hne_parts' : ∀ a : I', Nonempty ↥(P' a) := fun a ↦ (hP'.nonempty a).to_subtype
      have hxy_adj : H.Adj x y := by simp [H, hH_top, hyx.symm]
      rcases hstage' with ⟨hH'_bot, _⟩ | ⟨hH'_top, _⟩ | ⟨hH'_prime, hI'4⟩
      · -- Subcase 3a: H' = ⊥ (Gs x is a disjoint union of connected components).
        have hconn_CoQ : (univCoQTG (ks + 2)).Connected := connected_univCoQT (by omega)
        let eCoQx_bot : univCoQTG (ks + 2) ↪g (⊥ : SimpleGraph I').subst Gs' := by
          have e0 : univCoQTG (ks + 2) ↪g ((Gs x).modularQuotient P').subst Gs' :=
            isoGx.symm.toEmbedding.comp eCoQx
          rwa [hH'_bot] at e0
        obtain ⟨a₁, ⟨ea₁⟩⟩ := fiber_embedding_of_connected_subst_bot hconn_CoQ eCoQx_bot
        obtain ⟨a₂, ha21⟩ := exists_other_index hI'2 a₁
        have hno_a : ¬ H'.Adj a₂ a₁ := by simp [H', hH'_bot]
        obtain ⟨eSum_subst⟩ := subst_sum_unit_of_pair ha21 hno_a (hne_parts' a₂) ea₁
        let eSum_x : ((⊤ : SimpleGraph Unit) ⊕g (univCoQTG (ks + 2))) ↪g Gs x :=
          isoGx.toEmbedding.comp eSum_subst
        obtain ⟨eCoQs_subst⟩ := subst_join_of_pair hyx.symm hxy_adj eSum_x eCoQy
        exact Or.inr ⟨isoG.toEmbedding.comp eCoQs_subst⟩
      · -- Impossible since (Gs x)ᶜ is connected while H' = ⊤ on ≥ 2 nonempty parts!
        exfalso
        obtain ⟨a₁⟩ : Nonempty I' := Fintype.card_pos_iff.mp (by omega)
        obtain ⟨a₂, ha21⟩ := exists_other_index hI'2 a₁
        obtain ⟨w₁⟩ := hne_parts' a₁
        obtain ⟨w₂⟩ := hne_parts' a₂
        let eComplTop : ((⊤ : SimpleGraph I').subst Gs')ᶜ ≃g
            (⊥ : SimpleGraph I').subst (fun a ↦ (Gs' a)ᶜ) :=
          { toEquiv := Equiv.refl _
            map_rel_iff' := fun {p q} ↦ by
              rcases p with ⟨i, z₁⟩; rcases q with ⟨j, z₂⟩
              by_cases hij : i = j
              · subst hij; simp [compl_adj, subst_adj_mk_same]
              · simp [compl_adj, subst_adj_mk_of_ne hij, hij] }
        have hc_top : ((⊤ : SimpleGraph I').subst Gs')ᶜ.Connected := by
          have hc1 : (((Gs x).modularQuotient P').subst Gs')ᶜ.Connected :=
            isoGx.compl.connected_iff.mpr (hconnC_fib x)
          rwa [hH'_top] at hc1
        have hc_bot : ((⊥ : SimpleGraph I').subst (fun a ↦ (Gs' a)ᶜ)).Connected :=
          eComplTop.connected_iff.mp hc_top
        obtain ⟨p⟩ := hc_bot.preconnected ⟨a₁, w₁⟩ ⟨a₂, w₂⟩
        have heq_a : a₁ = a₂ := walk_fst_eq_of_subst_bot SimpleGraph.Embedding.refl p
        exact ha21 heq_a.symm
      · -- Subcase 3b: H' is prime on ≥ 4 vertices.
        have hlcw_Gx : (H'.subst Gs').linearCliqueWidth = (Gs x).linearCliqueWidth :=
          isoGx.linearCliqueWidth_eq
        have hlt_a : ∀ a : I', Nat.card ↥(P' a) < n :=
          fun a ↦ lt_trans (hlt_parts' a) (hlt_i x)
        have hm_part' : ∀ (a : I') (S : Set ↥(P' a)), 2 ≤ Nat.card ↥S →
            ((Gs' a).induce S).IsPrimeGraph → ((Gs' a).induce S).linearCliqueWidth ≤ m :=
          fun a ↦ induce_prime_lcw_le_of_embedding
            ((SimpleGraph.Embedding.induce (P x)).comp (SimpleGraph.Embedding.induce (P' a))) hm
        have hH'_le_m : H'.linearCliqueWidth ≤ m := by
          obtain ⟨embQ'⟩ := hP'.nonempty_quotient_embedding
          have hU' : H'.induce (Set.univ : Set I') ≃g H' :=
            { toEquiv := Equiv.Set.univ I', map_rel_iff' := Iff.rfl }
          have hcardU' : 2 ≤ Nat.card ↥(Set.univ : Set I') := by
            rw [Nat.card_congr (Equiv.Set.univ I'), Nat.card_eq_fintype_card]; omega
          exact hU'.symm.linearCliqueWidth_eq.trans_le
            (induce_prime_lcw_le_of_embedding
              ((SimpleGraph.Embedding.induce (P x)).comp embQ') hm
              Set.univ hcardU' (hU'.isPrimeGraph_iff.mpr hH'_prime))
        rcases prop_lcw_two_modules hI'2 Gs' with ⟨a, ha_eq⟩ | ⟨a, b, hab, ha_ge, hb_ge⟩
        · have ha_bound : (m + 2) * ((kt + 3) + (ks + 2)) ≤ (Gs' a).linearCliqueWidth := by
            rw [ha_eq, hlcw_Gx]
            have : (m + 2) * ((kt + 3) + (ks + 3)) =
                (m + 2) * ((kt + 3) + (ks + 2)) + m + 2 := by ring
            omega
          rcases ih _ (hlt_a a) rfl (hm_part' a) (by omega) (by omega) ha_bound with
            hQt_a | hCoQa
          · obtain ⟨eQt_a⟩ := hQt_a
            exact Or.inl ⟨(SimpleGraph.Embedding.induce (P x)).comp
              ((SimpleGraph.Embedding.induce (P' a)).comp eQt_a)⟩
          obtain ⟨eCoQa⟩ := hCoQa
          have h3_I' : 3 ≤ Nat.card I' := by rw [Nat.card_eq_fintype_card]; omega
          obtain ⟨c, hca_ne, hca_no⟩ := hH'_prime.exists_not_adj_of_three_le h3_I' a
          have hno_ca : ¬ H'.Adj c a := fun h ↦ hca_no h.symm
          obtain ⟨eSum_subst⟩ :=
            subst_sum_unit_of_pair hca_ne.symm hno_ca (hne_parts' c) eCoQa
          let eSum_x : ((⊤ : SimpleGraph Unit) ⊕g (univCoQTG (ks + 2))) ↪g Gs x :=
            isoGx.toEmbedding.comp eSum_subst
          obtain ⟨eCoQs_subst⟩ := subst_join_of_pair hyx.symm hxy_adj eSum_x eCoQy
          exact Or.inr ⟨isoG.toEmbedding.comp eCoQs_subst⟩
        · have ha_bound : (m + 2) * ((kt + 3) + (ks + 2)) ≤ (Gs' a).linearCliqueWidth := by
            rw [hlcw_Gx] at ha_ge
            have : (m + 2) * ((kt + 3) + (ks + 3)) =
                (m + 2) * ((kt + 3) + (ks + 2)) + m + 2 := by ring
            omega
          have hb_bound : (m + 2) * ((kt + 3) + (ks + 2)) ≤ (Gs' b).linearCliqueWidth := by
            rw [hlcw_Gx] at hb_ge
            have : (m + 2) * ((kt + 3) + (ks + 3)) =
                (m + 2) * ((kt + 3) + (ks + 2)) + m + 2 := by ring
            omega
          rcases ih _ (hlt_a a) rfl (hm_part' a) (by omega) (by omega) ha_bound with
            hQt_a | hCoQa
          · obtain ⟨eQt_a⟩ := hQt_a
            exact Or.inl ⟨(SimpleGraph.Embedding.induce (P x)).comp
              ((SimpleGraph.Embedding.induce (P' a)).comp eQt_a)⟩
          obtain ⟨eCoQa⟩ := hCoQa
          rcases ih _ (hlt_a b) rfl (hm_part' b) (by omega) (by omega) hb_bound with
            hQt_b | hCoQb
          · obtain ⟨eQt_b⟩ := hQt_b
            exact Or.inl ⟨(SimpleGraph.Embedding.induce (P x)).comp
              ((SimpleGraph.Embedding.induce (P' b)).comp eQt_b)⟩
          obtain ⟨eCoQb⟩ := hCoQb
          obtain ⟨c, hca_ne, hcb_ne, hmix⟩ :=
            exists_mixed_vertex_of_isPrimeGraph hI'4 hH'_prime hab
          by_cases hca_adj : H'.Adj c a
          · have hcb_no : ¬ H'.Adj c b := fun h ↦ hmix ⟨fun _ ↦ h, fun _ ↦ hca_adj⟩
            obtain ⟨eSum_subst⟩ := subst_sum_unit_of_pair hcb_ne hcb_no (hne_parts' c) eCoQb
            let eSum_x := isoGx.toEmbedding.comp eSum_subst
            obtain ⟨eCoQs_subst⟩ := subst_join_of_pair hyx.symm hxy_adj eSum_x eCoQy
            exact Or.inr ⟨isoG.toEmbedding.comp eCoQs_subst⟩
          · obtain ⟨eSum_subst⟩ := subst_sum_unit_of_pair hca_ne hca_adj (hne_parts' c) eCoQa
            let eSum_x := isoGx.toEmbedding.comp eSum_subst
            obtain ⟨eCoQs_subst⟩ := subst_join_of_pair hyx.symm hxy_adj eSum_x eCoQy
            exact Or.inr ⟨isoG.toEmbedding.comp eCoQs_subst⟩
    · -- Case 1: H is prime on ≥ 4 vertices.
      obtain ⟨z, hzx_ne, hzy_ne, hmix⟩ :=
        exists_mixed_vertex_of_isPrimeGraph hI4 hH_prime hyx.symm
      by_cases hxy_adj : H.Adj x y
      · -- x and y are adjacent: build \overline{Q}_s.
        by_cases hzx_adj : H.Adj z x
        · have hzy_no : ¬ H.Adj z y := fun h ↦ hmix ⟨fun _ ↦ h, fun _ ↦ hzx_adj⟩
          obtain ⟨eCoQs⟩ := subst_univCoQT_succ_of_triple hyx hzy_ne hzx_ne
            hzx_adj hzy_no hxy_adj.symm (hne_parts z) eCoQy eCoQx
          exact Or.inr ⟨isoG.toEmbedding.comp eCoQs⟩
        · have hzy_adj : H.Adj z y := by tauto
          obtain ⟨eCoQs⟩ := subst_univCoQT_succ_of_triple hyx.symm hzx_ne hzy_ne
            hzy_adj hzx_adj hxy_adj (hne_parts z) eCoQx eCoQy
          exact Or.inr ⟨isoG.toEmbedding.comp eCoQs⟩
      · -- x and y are nonadjacent: build Q_t = (K_1 ⋆ Q_{t-1}) ⊕ Q_{t-1}.
        by_cases hzx_adj : H.Adj z x
        · have hzy_no : ¬ H.Adj z y := fun h ↦ hmix ⟨fun _ ↦ h, fun _ ↦ hzx_adj⟩
          obtain ⟨eQt⟩ := subst_univQT_succ_of_triple hyx.symm hzx_ne hzy_ne
            hzx_adj hzy_no hxy_adj (hne_parts z) eQx eQy
          exact Or.inl ⟨isoG.toEmbedding.comp eQt⟩
        · have hzy_adj : H.Adj z y := by tauto
          have hyx_no : ¬ H.Adj y x := fun h ↦ hxy_adj h.symm
          obtain ⟨eQt⟩ := subst_univQT_succ_of_triple hyx hzy_ne hzx_ne
            hzy_adj hzx_adj hyx_no (hne_parts z) eQy eQx
          exact Or.inl ⟨isoG.toEmbedding.comp eQt⟩

/-- **Proposition 4.1**: if every prime induced subgraph (on at least two
vertices) of a finite graph `G` has linear clique-width at most `m`, and `t, s ≥ 1` satisfy
`(m + 2) * (t + s) ≤ G.linearCliqueWidth`, then `G` contains `Q_t` or `\overline{Q}_s` as an
induced subgraph. -/
theorem prop_main {V : Type*} [Finite V] {G : SimpleGraph V} {m t s : ℕ}
    (hm : ∀ (S : Set V), 2 ≤ Nat.card ↥S → (G.induce S).IsPrimeGraph →
      (G.induce S).linearCliqueWidth ≤ m)
    (ht : 1 ≤ t) (hs : 1 ≤ s) (hlcw : (m + 2) * (t + s) ≤ G.linearCliqueWidth) :
    univQTG t ⊴ G ∨ univCoQTG s ⊴ G :=
  prop_main_aux (Nat.card V) rfl hm ht hs hlcw

/-! ### Main Theorems 1.2 & 1.1 -/

/-- **Theorem 1.2**: a hereditary graph class `𝒞` has bounded
linear clique-width if and only if its prime members have bounded linear clique-width and `𝒞`
contains neither all quasi-threshold graphs nor all complements of quasi-threshold graphs. -/
theorem thm_primes_bdd_lcw {𝒞 : GraphClass} (h𝒞 : IsHereditaryGraphClass 𝒞) :
    HasBoundedLinearCliqueWidth 𝒞 ↔
      (∃ m : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
        𝒞 G → 2 ≤ Nat.card V → G.IsPrimeGraph → G.linearCliqueWidth ≤ m) ∧
      ¬ (∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), G.IsQuasiThreshold → 𝒞 G) ∧
      ¬ (∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), G.IsCoQuasiThreshold → 𝒞 G) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨⟨c, fun V _ G hG _ _ ↦ linearCliqueWidth_le_iff.mpr (hc G hG)⟩, ?_, ?_⟩
    · intro hallQT
      obtain ⟨V, instV, G, hGqt, hnot⟩ := unbounded_lcw_quasiThreshold c
      exact hnot (hc G (hallQT G hGqt))
    · intro hallCoQT
      obtain ⟨V, instV, G, hGcoqt, hnot⟩ := unbounded_lcw_coQuasiThreshold c
      exact hnot (hc G (hallCoQT G hGcoqt))
  · rintro ⟨⟨m, hm⟩, hnotQT, hnotCoQT⟩
    push Not at hnotQT hnotCoQT
    obtain ⟨V₁, instV₁, G₁, hG₁qt, hnotG₁⟩ := hnotQT
    obtain ⟨V₂, instV₂, G₂, hG₂coqt, hnotG₂⟩ := hnotCoQT
    obtain ⟨t, ht, hG₁_le⟩ := obs_universal_qt hG₁qt
    obtain ⟨s, hs, hG₂_le⟩ := obs_universal_coqt hG₂coqt
    have hnotQt : ¬ 𝒞 (univQTG t) := fun hQt ↦ hnotG₁ (h𝒞.of_isIndContained hG₁_le hQt)
    have hnotCoQs : ¬ 𝒞 (univCoQTG s) := fun hCoQs ↦ hnotG₂ (h𝒞.of_isIndContained hG₂_le hCoQs)
    rw [hasBoundedLinearCliqueWidth_iff_le]
    refine ⟨(m + 2) * (t + s), fun V _ G hG ↦ ?_⟩
    by_contra hgt
    have hge : (m + 2) * (t + s) ≤ G.linearCliqueWidth := by omega
    have hmG : ∀ (S : Set V), 2 ≤ Nat.card ↥S → (G.induce S).IsPrimeGraph →
        (G.induce S).linearCliqueWidth ≤ m := by
      intro S hcardS hprimeS
      have hGS : 𝒞 (G.induce S) := h𝒞.induce G S hG
      exact hm (G.induce S) hGS hcardS hprimeS
    rcases prop_main hmG ht hs hge with hQt_le | hCoQs_le
    · exact hnotQt (h𝒞.of_isIndContained hQt_le hG)
    · exact hnotCoQs (h𝒞.of_isIndContained hCoQs_le hG)

/-- **Theorem 1.1 (`\label{thm:bkv}`, Brignall–Korpelainen–Vatter)**: a hereditary class of
cographs has bounded linear clique-width if and only if it contains neither all quasi-threshold
graphs nor all complements of quasi-threshold graphs. -/
theorem thm_bkv {𝒞 : GraphClass} (h𝒞 : IsHereditaryGraphClass 𝒞)
    (hcog : ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒞 G → G.IsCograph) :
    HasBoundedLinearCliqueWidth 𝒞 ↔
      ¬ (∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), G.IsQuasiThreshold → 𝒞 G) ∧
      ¬ (∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), G.IsCoQuasiThreshold → 𝒞 G) := by
  rw [thm_primes_bdd_lcw h𝒞]
  have hprime_bdd : ∃ m : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
      𝒞 G → 2 ≤ Nat.card V → G.IsPrimeGraph → G.linearCliqueWidth ≤ m := by
    refine ⟨2, fun V _ G hG _ hprime ↦ ?_⟩
    have hnot3 : ¬ 3 ≤ Nat.card V := fun h3 ↦
      (hcog G hG).not_isPrimeGraph_of_three_le h3 hprime
    exact linearCliqueWidth_of_card_le_two (by omega)
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hprime_bdd, h⟩⟩

/-! ### Intended-domain non-vacuity verification -/

/-- Non-degenerate hereditary graph class of `{Q_3, \overline{Q}_3}`-free cographs: contains
non-trivial graphs such as `pathGraph 3` while having bounded linear clique-width by `thm_bkv`
and `thm_primes_bdd_lcw`. -/
theorem nonvacuity_hereditary_cograph_class :
    let 𝒞 : GraphClass := fun _ G ↦
      G.IsCograph ∧ G.IsInducedSubgraphFree (univQTG 3) ∧
      G.IsInducedSubgraphFree (univCoQTG 3)
    IsHereditaryGraphClass 𝒞 ∧
    𝒞 (pathGraph 3) ∧
    HasBoundedLinearCliqueWidth 𝒞 := by
  intro 𝒞
  have hhered : IsHereditaryGraphClass 𝒞 := by
    refine ⟨fun {V W} {G H} iso hG ↦ ?_, fun {V} G s hG ↦ ?_⟩
    · exact ⟨iso.isCograph_iff.mp hG.1,
        (iso.isInducedSubgraphFree_iff_left _).mp hG.2.1,
        (iso.isInducedSubgraphFree_iff_left _).mp hG.2.2⟩
    · exact ⟨hG.1.induce s, hG.2.1.induce s, hG.2.2.induce s⟩
  have hP3 : 𝒞 (pathGraph 3) := by
    have hcard_Q3 : 7 = Fintype.card (univQTVert 3) := by decide
    have hcard_CoQ3 : 7 = Fintype.card (univCoQTVert 3) := by decide
    refine ⟨?_, ?_, ?_⟩
    · rw [isCograph_iff_isInducedSubgraphFree, isInducedSubgraphFree_iff]
      refine ⟨fun e ↦ ?_⟩
      have := Fintype.card_le_of_injective e e.injective
      simp at this
    · rw [isInducedSubgraphFree_iff]
      refine ⟨fun e ↦ ?_⟩
      have := Fintype.card_le_of_injective e e.injective
      rw [← hcard_Q3, Fintype.card_fin] at this
      omega
    · rw [isInducedSubgraphFree_iff]
      refine ⟨fun e ↦ ?_⟩
      have := Fintype.card_le_of_injective e e.injective
      rw [← hcard_CoQ3, Fintype.card_fin] at this
      omega
  have hnotQT : ¬ (∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), G.IsQuasiThreshold → 𝒞 G) := by
    intro hall
    have hmem := hall (univQTG 3) (isQuasiThreshold_univQT 3)
    exact ((isInducedSubgraphFree_iff _ _).mp hmem.2.1).false SimpleGraph.Embedding.refl
  have hnotCoQT :
      ¬ (∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), G.IsCoQuasiThreshold → 𝒞 G) := by
    intro hall
    have hmem := hall (univCoQTG 3) (isCoQuasiThreshold_univCoQT 3)
    exact ((isInducedSubgraphFree_iff _ _).mp hmem.2.2).false SimpleGraph.Embedding.refl
  exact ⟨hhered, hP3, (thm_bkv hhered (fun _ _ _ hG ↦ hG.1)).mpr ⟨hnotQT, hnotCoQT⟩⟩

/-- Non-cograph hereditary class witness for `thm_primes_bdd_lcw`: `{C_5, Q_3, \overline{Q}_3}`
where prime graphs have size at most `4` (`P_4` is included and prime!), demonstrating that
`thm_primes_bdd_lcw` applies genuinely beyond cographs. -/
theorem nonvacuity_non_cograph_prime_class :
    let 𝒞 : GraphClass := fun V G ↦
      (∀ (S : Set V), 2 ≤ Nat.card ↥S → (G.induce S).IsPrimeGraph → Nat.card ↥S ≤ 4) ∧
      G.IsInducedSubgraphFree (univQTG 3) ∧
      G.IsInducedSubgraphFree (univCoQTG 3)
    IsHereditaryGraphClass 𝒞 ∧
    𝒞 (pathGraph 4) ∧
    ¬ (pathGraph 4).IsCograph ∧
    HasBoundedLinearCliqueWidth 𝒞 := by
  intro 𝒞
  have hhered : IsHereditaryGraphClass 𝒞 := by
    refine ⟨fun {V W} {G H} iso hG ↦ ?_, fun {V} G s hG ↦ ?_⟩
    · refine ⟨fun T h2 hprime ↦ ?_,
        (iso.isInducedSubgraphFree_iff_left _).mp hG.2.1,
        (iso.isInducedSubgraphFree_iff_left _).mp hG.2.2⟩
      let isoRange : H.induce T ≃g G.induce (iso.symm '' T) :=
        { toEquiv :=
            { toFun := fun x ↦ ⟨iso.symm x.1, ⟨x.1, x.2, rfl⟩⟩
              invFun := fun y ↦ ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
              left_inv := fun x ↦ Subtype.ext (iso.symm.injective (Classical.choose_spec
                (⟨x.1, x.2, rfl⟩ : ∃ a ∈ T, iso.symm a = iso.symm x.1)).2)
              right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.2).2 }
          map_rel_iff' := iso.symm.map_rel_iff }
      have hcardEq : Nat.card ↥T = Nat.card ↥(iso.symm '' T) :=
        Nat.card_congr isoRange.toEquiv
      rw [hcardEq] at h2 ⊢
      exact hG.1 _ h2 (isoRange.isPrimeGraph_iff.mp hprime)
    · refine ⟨fun T h2 hprime ↦ ?_, hG.2.1.induce s, hG.2.2.induce s⟩
      let e := SimpleGraph.Embedding.induce s (G := G)
      let isoRange : (G.induce s).induce T ≃g G.induce (e '' T) :=
        { toEquiv :=
            { toFun := fun x ↦ ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
              invFun := fun y ↦ ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
              left_inv := fun x ↦ Subtype.ext (e.injective (Classical.choose_spec
                (⟨x.1, x.2, rfl⟩ : ∃ a ∈ T, e a = e x.1)).2)
              right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.2).2 }
          map_rel_iff' := e.map_rel_iff }
      have hcardEq : Nat.card ↥T = Nat.card ↥(e '' T) := Nat.card_congr isoRange.toEquiv
      rw [hcardEq] at h2 ⊢
      exact hG.1 _ h2 (isoRange.isPrimeGraph_iff.mp hprime)
  have hP4 : 𝒞 (pathGraph 4) := by
    have hcard_Q3 : 7 = Fintype.card (univQTVert 3) := by decide
    have hcard_CoQ3 : 7 = Fintype.card (univCoQTVert 3) := by decide
    refine ⟨fun S _ _ ↦ ?_, ?_, ?_⟩
    · classical
      let _ : Fintype ↥S := Fintype.ofFinite ↥S
      have := Fintype.card_le_of_injective (Subtype.val : ↥S → Fin 4) Subtype.coe_injective
      rw [Nat.card_eq_fintype_card]; simpa using this
    · rw [isInducedSubgraphFree_iff]
      refine ⟨fun e ↦ ?_⟩
      have := Fintype.card_le_of_injective e e.injective
      rw [← hcard_Q3, Fintype.card_fin] at this; omega
    · rw [isInducedSubgraphFree_iff]
      refine ⟨fun e ↦ ?_⟩
      have := Fintype.card_le_of_injective e e.injective
      rw [← hcard_CoQ3, Fintype.card_fin] at this; omega
  have hnotCogP4 : ¬ (pathGraph 4).IsCograph := by
    rw [isCograph_iff_isInducedSubgraphFree, isInducedSubgraphFree_iff]
    exact fun h ↦ h.false SimpleGraph.Embedding.refl
  have hprime_bdd : ∃ m : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
      𝒞 G → 2 ≤ Nat.card V → G.IsPrimeGraph → G.linearCliqueWidth ≤ m := by
    refine ⟨4, fun V _ G hG h2 hprime ↦ ?_⟩
    have hU : G.induce (Set.univ : Set V) ≃g G :=
      { toEquiv := Equiv.Set.univ V, map_rel_iff' := Iff.rfl }
    have hcardU : Nat.card ↥(Set.univ : Set V) = Nat.card V :=
      Nat.card_congr (Equiv.Set.univ V)
    have hle4 : Nat.card V ≤ 4 := by
      rw [← hcardU]
      exact hG.1 Set.univ (hcardU.symm ▸ h2) (hU.isPrimeGraph_iff.mpr hprime)
    exact (linearCliqueWidth_le_card G).trans hle4
  have hnotQT : ¬ (∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), G.IsQuasiThreshold → 𝒞 G) := by
    intro hall
    exact ((isInducedSubgraphFree_iff _ _).mp
      (hall (univQTG 3) (isQuasiThreshold_univQT 3)).2.1).false SimpleGraph.Embedding.refl
  have hnotCoQT :
      ¬ (∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), G.IsCoQuasiThreshold → 𝒞 G) := by
    intro hall
    exact ((isInducedSubgraphFree_iff _ _).mp
      (hall (univCoQTG 3) (isCoQuasiThreshold_univCoQT 3)).2.2).false SimpleGraph.Embedding.refl
  exact ⟨hhered, hP4, hnotCogP4,
    (thm_primes_bdd_lcw hhered).mpr ⟨hprime_bdd, hnotQT, hnotCoQT⟩⟩

end Papers.arxiv_2602_22089
