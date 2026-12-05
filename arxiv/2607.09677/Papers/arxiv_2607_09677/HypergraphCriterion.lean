module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Jiao, Miaomiao Ren, "The finite basis
   problem for matrix semirings $\mathbf{M}_n(S_7)$", arXiv:2607.09677,
   https://arxiv.org/abs/2607.09677v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09677.Defs
public import PaperLib.Combinatorics.Hypergraph.HighGirthColoring

/-!
# Hypergraph Nonfinite-Basis Criterion

This module formalizes Lemma 3.1 of Jun Jiao and Miaomiao Ren,
*"The finite basis problem for matrix semirings $\mathbf{M}_n(S_7)$"* (`arXiv:2607.09677`),
originally due to Gao, Jackson, and Ren: if an equational variety $\mathcal{V}$ of constant-free
additively idempotent semirings contains $S_c(abc)$ and satisfies the hypergraph identity
$\mathbf{t}_{\mathbb{H}_n} \approx \mathbf{t}_{\mathbb{H}_n} + x_{v_n}$ for every $3$-uniform
non-$2$-colorable hypergraph $\mathbb{H}_n$ of girth $> 3\binom{3n}{2}$ without isolated vertices
($n \ge 2$), then $\mathcal{V}$ is not finitely based.

## Main declarations

- `gaoJacksonRen_hypergraph_criterion`: Lemma 3.1, proved unconditionally
  under standard Lean axioms via
  `FirstOrder.Language.not_isFinitelyBasedClass_of_forall_generated_mem_of_le` and
  `Hypergraph.exists_justNonTwoColorable_threeUniform_egirth_gt`.
-/

public section

open FirstOrder FirstOrder.Language CategoryTheory
open scoped Finset Hypergraph

namespace Papers.arxiv_2607_09677

/-! ### Finite Flat Hypergraph Test Semiring -/

section HypergraphSemiring

private inductive HGCritElem (V : Type*) : Type _
  | zero
  | omega
  | comp (w : V)
  | vert (v : V)
  deriving DecidableEq

private noncomputable def hgcMul {V : Type*} (H : Hypergraph V) [DecidableEq V] :
    HGCritElem V → HGCritElem V → HGCritElem V
  | .vert u, .vert v => by
      classical
      exact if h : u ≠ v ∧ ∃ w : V, ({u, v, w} : Set V) ∈ E(H) then
        .comp h.2.choose else .zero
  | .comp w, .vert v => if w = v then .omega else .zero
  | .vert v, .comp w => if w = v then .omega else .zero
  | _, _ => .zero

private lemma hgcMul_vert_vert {V : Type*} (H : Hypergraph V) [DecidableEq V] (u v : V) :
    hgcMul H (.vert u) (.vert v) =
      @dite _ (u ≠ v ∧ ∃ w : V, ({u, v, w} : Set V) ∈ E(H)) (Classical.propDecidable _)
        (fun h ↦ .comp h.2.choose) (fun _ ↦ .zero) := by
  dsimp only [hgcMul]; congr

private lemma hgcMul_comp_vert {V : Type*} (H : Hypergraph V) [DecidableEq V] (w v : V) :
    hgcMul H (.comp w) (.vert v) = if w = v then .omega else .zero := rfl

private lemma hgcMul_vert_comp {V : Type*} (H : Hypergraph V) [DecidableEq V] (v w : V) :
    hgcMul H (.vert v) (.comp w) = if w = v then .omega else .zero := rfl

private lemma hgcMul_zero_left {V : Type*} (H : Hypergraph V) [DecidableEq V] (x : HGCritElem V) :
    hgcMul H .zero x = .zero := by cases x <;> rfl

private lemma hgcMul_zero_right {V : Type*} (H : Hypergraph V) [DecidableEq V] (x : HGCritElem V) :
    hgcMul H x .zero = .zero := by cases x <;> rfl

private lemma hgcMul_omega_left {V : Type*} (H : Hypergraph V) [DecidableEq V] (x : HGCritElem V) :
    hgcMul H .omega x = .zero := by cases x <;> rfl

private lemma hgcMul_omega_right {V : Type*} (H : Hypergraph V) [DecidableEq V] (x : HGCritElem V) :
    hgcMul H x .omega = .zero := by cases x <;> rfl

private lemma ncard_pair_le_two {V : Type*} (u v : V) : ({u, v} : Set V).ncard ≤ 2 := by
  classical
  have hfin : ({u, v} : Set V).Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hsub : hfin.toFinset ⊆ ({u, v} : Finset V) := fun x hx ↦ by
    have := hfin.mem_toFinset.mp hx; simp_all
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma triple_unique_of_isLinear {V : Type*} {H : Hypergraph V} (hu3 : H.IsUniform 3)
    (hlin : H.IsLinear) {u v w₁ w₂ : V} (huv : u ≠ v)
    (he₁ : ({u, v, w₁} : Set V) ∈ E(H)) (he₂ : ({u, v, w₂} : Set V) ∈ E(H)) :
    w₁ = w₂ := by
  have heq : ({u, v, w₁} : Set V) = {u, v, w₂} := by
    by_contra hne
    exact huv (hlin.inter_subsingleton he₁ he₂ hne ⟨by simp, by simp⟩ ⟨by simp, by simp⟩)
  have hw₁_not : w₁ ∉ ({u, v} : Set V) := by
    rintro (rfl | rfl)
    · have hc := hu3.ncard_eq he₁
      have hset : ({w₁, v, w₁} : Set V) = {w₁, v} := by ext; simp [or_comm]
      rw [hset] at hc
      have hle := ncard_pair_le_two w₁ v
      omega
    · have hc := hu3.ncard_eq he₁
      have hset : ({u, w₁, w₁} : Set V) = {u, w₁} := by ext; simp
      rw [hset] at hc
      have hle := ncard_pair_le_two u w₁
      omega
  have hm : w₁ ∈ ({u, v, w₂} : Set V) := heq ▸ by simp
  rcases hm with rfl | rfl | rfl
  · exact (hw₁_not (Or.inl rfl)).elim
  · exact (hw₁_not (Or.inr rfl)).elim
  · rfl

private lemma hgcMul_comm {V : Type*} {H : Hypergraph V} [DecidableEq V]
    (hu3 : H.IsUniform 3) (hlin : H.IsLinear) (a b : HGCritElem V) :
    hgcMul H a b = hgcMul H b a := by
  classical
  cases a <;> cases b <;> try rfl
  rename_i u v
  rw [hgcMul_vert_vert, hgcMul_vert_vert]
  have hpair : ∀ x y z : V, ({x, y, z} : Set V) = {y, x, z} := fun x y z ↦ by
    ext t; simp [or_left_comm]
  split_ifs with h1 h2 h2
  · congr 1
    exact triple_unique_of_isLinear hu3 hlin h1.1 h1.2.choose_spec
      (hpair v u _ ▸ h2.2.choose_spec)
  · exact (h2 ⟨h1.1.symm, let ⟨w, hw⟩ := h1.2; ⟨w, hpair u v w ▸ hw⟩⟩).elim
  · exact (h1 ⟨h2.1.symm, let ⟨w, hw⟩ := h2.2; ⟨w, hpair v u w ▸ hw⟩⟩).elim
  · rfl

private lemma hgcMul_vert_vert_vert {V : Type*} {H : Hypergraph V} [DecidableEq V]
    (hu3 : H.IsUniform 3) (hlin : H.IsLinear) (u v w : V) :
    hgcMul H (hgcMul H (.vert u) (.vert v)) (.vert w) =
      @dite _ (({u, v, w} : Set V) ∈ E(H)) (Classical.propDecidable _)
        (fun _ ↦ .omega) (fun _ ↦ .zero) := by
  classical
  rw [hgcMul_vert_vert]
  split_ifs with h1 he he
  · rw [hgcMul_comp_vert]
    have hw' : h1.2.choose = w :=
      triple_unique_of_isLinear hu3 hlin h1.1 h1.2.choose_spec he
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hw').elim)]
  · rw [hgcMul_comp_vert]
    have hne : h1.2.choose ≠ w := fun hw' ↦ he (hw' ▸ h1.2.choose_spec)
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
  · exfalso; apply h1
    refine ⟨fun huv ↦ ?_, ⟨w, he⟩⟩
    subst huv
    have hc := hu3.ncard_eq he
    have hset : ({u, u, w} : Set V) = {u, w} := by ext; simp
    rw [hset] at hc
    have hle := ncard_pair_le_two u w
    omega
  · rw [hgcMul_zero_left]

private lemma hgcMul_assoc {V : Type*} {H : Hypergraph V} [DecidableEq V]
    (hu3 : H.IsUniform 3) (hlin : H.IsLinear) (a b c : HGCritElem V) :
    hgcMul H (hgcMul H a b) c = hgcMul H a (hgcMul H b c) := by
  classical
  have hL_not_vert : ∀ x y z : HGCritElem V, (∀ u, x ≠ .vert u) →
      hgcMul H (hgcMul H x y) z = .zero := by
    intro x y z hx
    cases x with
    | zero => rw [hgcMul_zero_left, hgcMul_zero_left]
    | omega => rw [hgcMul_omega_left, hgcMul_zero_left]
    | vert u => exact (hx u rfl).elim
    | comp w =>
      cases y with
      | zero => rw [hgcMul_zero_right, hgcMul_zero_left]
      | omega => rw [hgcMul_omega_right, hgcMul_zero_left]
      | comp _ => change hgcMul H .zero z = .zero; rw [hgcMul_zero_left]
      | vert v =>
        rw [hgcMul_comp_vert]; split_ifs
        · rw [hgcMul_omega_left]
        · rw [hgcMul_zero_left]
  have hR_not_vert : ∀ x y z : HGCritElem V, (∀ u, z ≠ .vert u) →
      hgcMul H x (hgcMul H y z) = .zero := by
    intro x y z hz
    rw [hgcMul_comm hu3 hlin x _, hgcMul_comm hu3 hlin y z]
    exact hL_not_vert z y x hz
  cases a with
  | zero => rw [hgcMul_zero_left, hgcMul_zero_left, hgcMul_zero_left]
  | omega => rw [hgcMul_omega_left, hgcMul_zero_left, hgcMul_omega_left]
  | comp w =>
    rw [hL_not_vert (.comp w) b c (fun _ h ↦ by cases h)]
    cases c with
    | zero => rw [hgcMul_zero_right, hgcMul_zero_right]
    | omega => rw [hgcMul_omega_right, hgcMul_zero_right]
    | comp _ => exact (hR_not_vert (.comp w) b _ (fun _ h ↦ by cases h)).symm
    | vert u =>
      cases b with
      | zero => rw [hgcMul_zero_left, hgcMul_zero_right]
      | omega => rw [hgcMul_omega_left, hgcMul_zero_right]
      | comp _ =>
        rw [hgcMul_comp_vert]; split_ifs
        · rw [hgcMul_omega_right]
        · rw [hgcMul_zero_right]
      | vert v =>
        change .zero = hgcMul H (.comp w) (hgcMul H (.vert v) (.vert u))
        rw [hgcMul_vert_vert]; split_ifs <;> rfl
  | vert u =>
    cases c with
    | zero => rw [hgcMul_zero_right, hgcMul_zero_right, hgcMul_zero_right]
    | omega => rw [hgcMul_omega_right, hgcMul_omega_right, hgcMul_zero_right]
    | comp w =>
      rw [hR_not_vert (.vert u) b (.comp w) (fun _ h ↦ by cases h)]
      cases b with
      | zero => rw [hgcMul_zero_right, hgcMul_zero_left]
      | omega => rw [hgcMul_omega_right, hgcMul_zero_left]
      | comp _ =>
        rw [hgcMul_vert_comp]; split_ifs
        · rw [hgcMul_omega_left]
        · rw [hgcMul_zero_left]
      | vert v =>
        change hgcMul H (hgcMul H (.vert u) (.vert v)) (.comp w) = .zero
        rw [hgcMul_vert_vert]; split_ifs <;> rfl
    | vert w =>
      cases b with
      | zero => rw [hgcMul_zero_right, hgcMul_zero_left, hgcMul_zero_right]
      | omega => rw [hgcMul_omega_right, hgcMul_zero_left, hgcMul_omega_left, hgcMul_zero_right]
      | comp z =>
        rw [hgcMul_vert_comp, hgcMul_comp_vert]; split_ifs <;> simp [hgcMul_omega_left,
          hgcMul_omega_right, hgcMul_zero_left, hgcMul_zero_right]
      | vert v =>
        rw [hgcMul_vert_vert_vert hu3 hlin, hgcMul_comm hu3 hlin (.vert u) _,
          hgcMul_comm hu3 hlin (.vert v) (.vert w), hgcMul_vert_vert_vert hu3 hlin]
        have hset : (({w, v, u} : Set V) ∈ E(H)) ↔ (({u, v, w} : Set V) ∈ E(H)) := by
          have : ({w, v, u} : Set V) = {u, v, w} := by ext; simp [or_left_comm, or_comm]
          rw [this]
        split_ifs with h1 h2 h2
        · rfl
        · exact (h2 (hset.mpr h1)).elim
        · exact (h1 (hset.mp h2)).elim
        · rfl

private lemma hgcMul_left_cancel {V : Type*} {H : Hypergraph V} [DecidableEq V]
    (hu3 : H.IsUniform 3) (hlin : H.IsLinear) {a b c : HGCritElem V}
    (heq : hgcMul H a b = hgcMul H a c) (hne : hgcMul H a b ≠ .zero) : b = c := by
  classical
  cases a with
  | zero => exact (hne (hgcMul_zero_left H b)).elim
  | omega => exact (hne (hgcMul_omega_left H b)).elim
  | comp w =>
    cases b with
    | zero | omega | comp _ => exact (hne rfl).elim
    | vert v =>
      rw [hgcMul_comp_vert] at heq hne
      by_cases hwv : w = v
      · subst hwv
        rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at heq
        cases c with
        | zero | omega | comp _ => cases heq
        | vert v' =>
          rw [hgcMul_comp_vert] at heq
          by_cases hwv' : w = v'
          · exact congrArg HGCritElem.vert hwv'
          · rw [ite_eq_right_iff.mpr (fun h ↦ (hwv' h).elim)] at heq
            cases heq
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hwv h).elim)] at hne
        exact (hne rfl).elim
  | vert u =>
    cases b with
    | zero | omega => exact (hne rfl).elim
    | comp w =>
      rw [hgcMul_vert_comp] at heq hne
      by_cases hwu : w = u
      · subst hwu
        rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at heq
        cases c with
        | zero | omega => cases heq
        | vert v' =>
          rw [hgcMul_vert_vert] at heq
          split_ifs at heq
        | comp w' =>
          rw [hgcMul_vert_comp] at heq
          by_cases hw'w : w' = w
          · exact congrArg HGCritElem.comp hw'w.symm
          · rw [ite_eq_right_iff.mpr (fun h ↦ (hw'w h).elim)] at heq
            cases heq
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hwu h).elim)] at hne
        exact (hne rfl).elim
    | vert v =>
      rw [hgcMul_vert_vert] at heq hne
      split_ifs at heq hne with h1
      · cases c with
        | zero | omega => cases heq
        | comp w' =>
          rw [hgcMul_vert_comp] at heq
          split_ifs at heq
        | vert v' =>
          rw [hgcMul_vert_vert] at heq
          split_ifs at heq with h2
          · have hw : h1.2.choose = h2.2.choose := HGCritElem.comp.inj heq
            have hpair : ∀ x y z : V, ({x, y, z} : Set V) = {x, z, y} := fun x y z ↦ by
              ext t; simp [or_comm]
            have huw : u ≠ h1.2.choose := fun huw_eq ↦ by
              have hc := hu3.ncard_eq h1.2.choose_spec
              have hset : ({u, v, u} : Set V) = {u, v} := by ext; simp [or_comm]
              rw [← huw_eq, hset] at hc
              have hle := ncard_pair_le_two u v
              omega
            have hv : v = v' := triple_unique_of_isLinear hu3 hlin huw
              (hpair u v _ ▸ h1.2.choose_spec) (hw ▸ hpair u v' _ ▸ h2.2.choose_spec)
            exact congrArg HGCritElem.vert hv
      · exact (hne rfl).elim

@[instance_reducible]
private noncomputable def instSemigroupWithZeroHGCrit {V : Type*} (H : Hypergraph V)
    [DecidableEq V] (hu3 : H.IsUniform 3) (hlin : H.IsLinear) :
    SemigroupWithZero (HGCritElem V) where
  mul := hgcMul H
  mul_assoc := hgcMul_assoc hu3 hlin
  zero := .zero
  zero_mul := hgcMul_zero_left H
  mul_zero := hgcMul_zero_right H

@[instance_reducible]
private noncomputable def instAddIdempSemiringHGCrit {V : Type*} (H : Hypergraph V)
    [DecidableEq V] (hu3 : H.IsUniform 3) (hlin : H.IsLinear) :
    AddIdempSemiring (HGCritElem V) :=
  let instSWZ : SemigroupWithZero (HGCritElem V) := instSemigroupWithZeroHGCrit H hu3 hlin
  @AddIdempSemiring.ofZeroCancellative (HGCritElem V) instSWZ inferInstance
    (fun {_ _ _} heq hne ↦ hgcMul_left_cancel hu3 hlin heq hne)
    (fun {a b c} heq hne ↦ hgcMul_left_cancel hu3 hlin
      ((hgcMul_comm hu3 hlin a b).symm.trans (heq.trans (hgcMul_comm hu3 hlin c b)))
      ((hgcMul_comm hu3 hlin a b).symm ▸ hne))

private lemma realize_hypergraphTerm_eq_omega {V : Type*} (H : Hypergraph V) [Fintype V]
    [DecidableEq V] (hu3 : H.IsUniform 3) (hlin : H.IsLinear) (hE : E(H).Nonempty) :
    @Term.realize _ (HGCritElem V)
      (@AddIdempSemiring.toStructure _ (instAddIdempSemiringHGCrit H hu3 hlin)) _
      (HGCritElem.vert (V := V)) (hypergraphTerm H hu3 hE) = .omega := by
  classical
  let instAI : AddIdempSemiring (HGCritElem V) := instAddIdempSemiringHGCrit H hu3 hlin
  have hword : ∀ z ∈ hypergraphWordFinset H,
      @Term.realize _ (HGCritElem V) (@AddIdempSemiring.toStructure _ instAI) _
        (HGCritElem.vert (V := V)) z.toTerm = .omega := by
    intro z hz
    rw [mem_hypergraphWordFinset_iff] at hz
    obtain ⟨u, v, w, _, _, _, he, rfl⟩ := hz
    rw [@FreeSemigroup.realize_toTerm _ (HGCritElem V) instAI.toAdd instAI.toSemigroup _ _]
    change hgcMul H (hgcMul H (.vert u) (.vert v)) (.vert w) = .omega
    rw [hgcMul_vert_vert_vert hu3 hlin]
    split_ifs
    rfl
  rw [@AddIdempSemiring.realize_eq_finsetSum_wordSupport (HGCritElem V) V instAI
    (@AddIdempSemiring.toStructure _ instAI)
    (@AddIdempSemiring.instCompatibleToStructure _ instAI)]
  refine @AddIdempSemiring.natLE_antisymm (HGCritElem V) instAI _ _ ?_ ?_
  · refine (@AddIdempSemiring.finsetSum_natLE_iff (HGCritElem V) instAI _ _ _ _).mpr fun z hz ↦ ?_
    rw [wordSupport_hypergraphTerm] at hz
    have hzw := hword z hz
    rw [@FreeSemigroup.realize_toTerm _ (HGCritElem V) instAI.toAdd instAI.toSemigroup _ _] at hzw
    rw [hzw]
  · obtain ⟨z₀, hz₀⟩ := hypergraphWordFinset_nonempty hu3 hE
    have hzw := hword z₀ hz₀
    rw [@FreeSemigroup.realize_toTerm _ (HGCritElem V) instAI.toAdd instAI.toSemigroup _ _] at hzw
    rw [← hzw]
    refine @AddIdempSemiring.natLE_finsetSum (HGCritElem V) instAI _ _ _ _ z₀ ?_
    rwa [wordSupport_hypergraphTerm]

end HypergraphSemiring

/-! ### Acyclicity and Separating Rainbow $3$-Colorings -/

section AcyclicRainbow

private def IsRainbowThreeColoring {V : Type*} (G : Hypergraph V) (r : V → Fin 3) : Prop :=
  ∀ e ∈ E(G), ∃ x ∈ e, ∃ y ∈ e, ∃ z ∈ e, r x = 0 ∧ r y = 1 ∧ r z = 2

private def twoInterEdgeSet {V : Type*} (H : Hypergraph V) (U : Finset V) : Set (Set V) :=
  {e ∈ E(H) | 2 ≤ (e ∩ (U : Set V)).ncard}

private lemma isAcyclic_edgeInduce_twoInter {V : Type*} {H : Hypergraph V}
    (hu3 : H.IsUniform 3) (hEfin : E(H).Finite) {n : ℕ} (hn : 2 ≤ n)
    (hgirth : ((3 * (3 * n).choose 2 : ℕ) : ℕ∞) < H.egirth)
    {U : Finset V} (hU : U.card ≤ 3 * n) :
    (H.edgeInduce (twoInterEdgeSet H U)).IsAcyclic := by
  classical
  have h3_le : ((3 : ℕ) : ℕ∞) ≤ H.egirth := by
    refine le_trans ?_ (le_of_lt hgirth)
    have hch : 15 ≤ (3 * n).choose 2 :=
      le_trans (by decide : 15 ≤ (6 : ℕ).choose 2) (Nat.choose_le_choose 2 (by omega))
    exact_mod_cast (show 3 ≤ 3 * (3 * n).choose 2 by omega)
  have hlin : H.IsLinear := H.three_le_egirth_iff_isLinear.mp h3_le
  set H₂ := H.edgeInduce (twoInterEdgeSet H U)
  have hE₂_fin : E(H₂).Finite := hEfin.subset fun _ he ↦ he.2
  let E₂ : Finset (Finset V) :=
    hE₂_fin.toFinset.attach.image fun e ↦
      (hu3.finite_of_mem (hE₂_fin.mem_toFinset.mp e.2).2).toFinset
  have hmemE₂ : ∀ e : Finset V, e ∈ E₂ ↔ (e : Set V) ∈ E(H₂) := fun e ↦ by
    simp only [E₂, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨f, hf, rfl⟩
      have hfH₂ : f ∈ E(H₂) := hE₂_fin.mem_toFinset.mp hf
      rwa [Set.Finite.coe_toFinset]
    · intro he
      refine ⟨(e : Set V), hE₂_fin.mem_toFinset.mpr he, Finset.coe_injective ?_⟩
      exact Set.Finite.coe_toFinset _
  have hpair_ex : ∀ e ∈ E₂, ∃ p ∈ U.powersetCard 2, p ⊆ e := by
    intro e he
    have heH₂ : (e : Set V) ∈ E(H₂) := (hmemE₂ e).mp he
    have h2le : 2 ≤ (e ∩ U).card := by
      have hcoe : ((e ∩ U : Finset V) : Set V) = (e : Set V) ∩ (U : Set V) :=
        Finset.coe_inter e U
      rw [← Set.ncard_coe_finset, hcoe]
      exact heH₂.1.2
    obtain ⟨p, hp_sub, hp_card⟩ := Finset.exists_subset_card_eq h2le
    exact ⟨p, Finset.mem_powersetCard.mpr
      ⟨hp_sub.trans Finset.inter_subset_right, hp_card⟩,
      hp_sub.trans Finset.inter_subset_left⟩
  let pickPair : E₂ → U.powersetCard 2 := fun e ↦
    ⟨(hpair_ex e.1 e.2).choose, (hpair_ex e.1 e.2).choose_spec.1⟩
  have hpick_inj : Function.Injective pickPair := fun e₁ e₂ heq ↦ by
    have h1 := (hpair_ex e₁.1 e₁.2).choose_spec.2
    have h2 := (hpair_ex e₂.1 e₂.2).choose_spec.2
    have hp_eq : (hpair_ex e₁.1 e₁.2).choose = (hpair_ex e₂.1 e₂.2).choose :=
      congrArg Subtype.val heq
    rw [← hp_eq] at h2
    have hp_card : (hpair_ex e₁.1 e₁.2).choose.card = 2 :=
      (Finset.mem_powersetCard.mp (hpair_ex e₁.1 e₁.2).choose_spec.1).2
    obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp hp_card
    have he₁H : (e₁.1 : Set V) ∈ E(H) := ((hmemE₂ e₁.1).mp e₁.2).1.1
    have he₂H : (e₂.1 : Set V) ∈ E(H) := ((hmemE₂ e₂.1).mp e₂.2).1.1
    have hx1 : x ∈ (e₁.1 : Set V) := h1 (hxy_eq ▸ by simp)
    have hy1 : y ∈ (e₁.1 : Set V) := h1 (hxy_eq ▸ by simp)
    have hx2 : x ∈ (e₂.1 : Set V) := h2 (hxy_eq ▸ by simp)
    have hy2 : y ∈ (e₂.1 : Set V) := h2 (hxy_eq ▸ by simp)
    apply Subtype.ext
    apply Finset.coe_injective
    by_contra hne
    exact hxy (hlin.inter_subsingleton he₁H he₂H hne ⟨hx1, hx2⟩ ⟨hy1, hy2⟩)
  have hE₂_card : E₂.card ≤ (3 * n).choose 2 := by
    calc E₂.card ≤ (U.powersetCard 2).card := by
          simpa using Fintype.card_le_of_injective pickPair hpick_inj
      _ = U.card.choose 2 := Finset.card_powersetCard 2 U
      _ ≤ (3 * n).choose 2 := Nat.choose_le_choose 2 hU
  rw [← Hypergraph.egirth_eq_top_iff_isAcyclic]
  by_contra hne_top
  have hlt_top : H₂.egirth < ⊤ := lt_top_iff_ne_top.mpr hne_top
  have hex : ∃ u : V, ∃ w : H₂.Walk u u, w.IsCycle := by
    by_contra hall
    push Not at hall
    have htop : (⊤ : ℕ∞) ≤ H₂.egirth := by
      rw [Hypergraph.egirth_def]
      exact le_iInf fun u ↦ le_iInf fun w ↦ le_iInf fun hw ↦ (hall u w hw).elim
    exact not_lt_of_ge htop hlt_top
  obtain ⟨u, w, hw⟩ := hex
  have hedge_map : ∀ f ∈ w.edges, ∃ e ∈ E₂, (e : Set V) = f := fun f hf ↦ by
    have hfH₂ : f ∈ E(H₂) := w.mem_edgeSet_of_mem_edges hf
    have hfin : f.Finite := hu3.finite_of_mem hfH₂.2
    exact ⟨hfin.toFinset, (hmemE₂ hfin.toFinset).mpr
      (by rwa [Set.Finite.coe_toFinset]), Set.Finite.coe_toFinset hfin⟩
  let toE₂ : Fin w.edges.length → E₂ := fun i ↦
    ⟨(hedge_map (w.edges[i]) (List.getElem_mem _)).choose,
     (hedge_map (w.edges[i]) (List.getElem_mem _)).choose_spec.1⟩
  have hinj : Function.Injective toE₂ := fun i j heq ↦ by
    have h1 := (hedge_map (w.edges[i]) (List.getElem_mem _)).choose_spec.2
    have h2 := (hedge_map (w.edges[j]) (List.getElem_mem _)).choose_spec.2
    have hget : w.edges[i] = w.edges[j] :=
      h1.symm.trans ((congrArg (fun s : Finset V ↦ (s : Set V))
        (congrArg Subtype.val heq)).trans h2)
    exact Fin.ext ((List.Nodup.getElem_inj_iff hw.2.2).mp hget)
  have hlen_le : w.length ≤ E₂.card := by
    rw [← w.length_edges]
    simpa using Fintype.card_le_of_injective toE₂ hinj
  have hgt := Hypergraph.lt_egirth.mp hgirth u
    (w.ofSubhypergraph (H.isSubhypergraph_edgeInduce (twoInterEdgeSet H U)))
    (hw.ofSubhypergraph (H.isSubhypergraph_edgeInduce (twoInterEdgeSet H U)))
  rw [w.length_ofSubhypergraph] at hgt
  omega

private lemma rainbow_permute_step {V : Type*}
    {G : Hypergraph V} (hAcyc : G.IsAcyclic)
    {e : Set V} (he : e ∈ E(G)) (r' : V → Fin 3)
    (hr' : IsRainbowThreeColoring (G.deleteEdge e) r')
    {a b d : V} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (heq_set : ({a, b, d} : Set V) = e)
    (ca cb cd : Fin 3) (hcab : ca ≠ cb) (hcad : ca ≠ cd) (hcbd : cb ≠ cd) :
    let G' := G.deleteEdge e
    let r : V → Fin 3 := fun x ↦
      @ite _ (x ∈ G'.componentOf a) (Classical.propDecidable _) (Equiv.swap (r' a) ca (r' x))
        (@ite _ (x ∈ G'.componentOf b) (Classical.propDecidable _) (Equiv.swap (r' b) cb (r' x))
          (@ite _ (x ∈ G'.componentOf d) (Classical.propDecidable _) (Equiv.swap (r' d) cd (r' x))
            (r' x)))
    IsRainbowThreeColoring G r := by
  classical
  intro G' r f hf
  have hae : a ∈ e := heq_set ▸ by simp
  have hbe : b ∈ e := heq_set ▸ by simp
  have hde : d ∈ e := heq_set ▸ by simp
  have ha_mem := G'.mem_componentOf_self (G.mem_vertexSet_of_mem_edgeSet he hae)
  have hb_mem := G'.mem_componentOf_self (G.mem_vertexSet_of_mem_edgeSet he hbe)
  have hd_mem := G'.mem_componentOf_self (G.mem_vertexSet_of_mem_edgeSet he hde)
  have hb_not_a : b ∉ G'.componentOf a :=
    Set.disjoint_right.mp (hAcyc.disjoint_componentOf_deleteEdge he hae hbe hab) hb_mem
  have hd_not_a : d ∉ G'.componentOf a :=
    Set.disjoint_right.mp (hAcyc.disjoint_componentOf_deleteEdge he hae hde had) hd_mem
  have hd_not_b : d ∉ G'.componentOf b :=
    Set.disjoint_right.mp (hAcyc.disjoint_componentOf_deleteEdge he hbe hde hbd) hd_mem
  by_cases hfe : f = e
  · subst hfe
    have hra : r a = ca := by
      dsimp only [r]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h ha_mem).elim), Equiv.swap_apply_left]
    have hrb : r b = cb := by
      dsimp only [r]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hb_not_a h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hb_mem).elim), Equiv.swap_apply_left]
    have hrd : r d = cd := by
      dsimp only [r]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hd_not_a h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hd_not_b h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hd_mem).elim), Equiv.swap_apply_left]
    have hpick : ∀ q : Fin 3, ∃ t ∈ f, r t = q := fun q ↦ by
      fin_cases q
      · by_cases h0a : ca = 0
        · exact ⟨a, hae, hra.trans h0a⟩
        · by_cases h0b : cb = 0
          · exact ⟨b, hbe, hrb.trans h0b⟩
          · refine ⟨d, hde, hrd.trans ?_⟩
            fin_cases ca <;> fin_cases cb <;> fin_cases cd <;> simp_all
      · by_cases h1a : ca = 1
        · exact ⟨a, hae, hra.trans h1a⟩
        · by_cases h1b : cb = 1
          · exact ⟨b, hbe, hrb.trans h1b⟩
          · refine ⟨d, hde, hrd.trans ?_⟩
            fin_cases ca <;> fin_cases cb <;> fin_cases cd <;> simp_all
      · by_cases h2a : ca = 2
        · exact ⟨a, hae, hra.trans h2a⟩
        · by_cases h2b : cb = 2
          · exact ⟨b, hbe, hrb.trans h2b⟩
          · refine ⟨d, hde, hrd.trans ?_⟩
            fin_cases ca <;> fin_cases cb <;> fin_cases cd <;> simp_all
    obtain ⟨x, hx, hrx⟩ := hpick 0
    obtain ⟨y, hy, hry⟩ := hpick 1
    obtain ⟨z, hz, hrz⟩ := hpick 2
    exact ⟨x, hx, y, hy, z, hz, hrx, hry, hrz⟩
  · have hf' : f ∈ E(G') := ⟨hf, hfe⟩
    obtain ⟨x₀, hx₀, y₀, hy₀, z₀, hz₀, hr₀, hr₁, hr₂⟩ := hr' f hf'
    let perm : V → (Fin 3 ≃ Fin 3) := fun x ↦
      if x ∈ G'.componentOf a then Equiv.swap (r' a) ca
      else if x ∈ G'.componentOf b then Equiv.swap (r' b) cb
      else if x ∈ G'.componentOf d then Equiv.swap (r' d) cd
      else Equiv.refl (Fin 3)
    have hr_eq : ∀ x : V, r x = perm x (r' x) := fun x ↦ by
      dsimp only [r, perm]; split_ifs <;> rfl
    have hsame : ∀ t ∈ f, perm t = perm x₀ := fun t ht ↦ by
      have hmem_iff : ∀ x : V, t ∈ G'.componentOf x ↔ x₀ ∈ G'.componentOf x := fun x ↦ by
        rw [Hypergraph.mem_componentOf_iff, Hypergraph.mem_componentOf_iff]
        have hx₀t : G'.VertReachable x₀ t :=
          Hypergraph.mem_componentOf_iff.mp (G'.subset_componentOf_of_mem_edgeSet hf' hx₀ ht)
        exact ⟨fun hxt ↦ hxt.trans hx₀t.symm, fun hxx₀ ↦ hxx₀.trans hx₀t⟩
      simp only [perm, hmem_iff a, hmem_iff b, hmem_iff d]
    let σ := perm x₀
    have hpick : ∀ q : Fin 3, ∃ t ∈ f, r t = q := fun q ↦ by
      have hq : σ (σ.symm q) = q := σ.apply_symm_apply q
      generalize h : σ.symm q = c
      fin_cases c
      · exact ⟨x₀, hx₀, by simpa [hr_eq, h, hr₀] using hq⟩
      · exact ⟨y₀, hy₀, by simpa [hr_eq, hsame y₀ hy₀, h, hr₁] using hq⟩
      · exact ⟨z₀, hz₀, by simpa [hr_eq, hsame z₀ hz₀, h, hr₂] using hq⟩
    obtain ⟨x, hx, hrx⟩ := hpick 0
    obtain ⟨y, hy, hry⟩ := hpick 1
    obtain ⟨z, hz, hrz⟩ := hpick 2
    exact ⟨x, hx, y, hy, z, hz, hrx, hry, hrz⟩

private lemma fin3_swap_ne_of_two (ra rb rx ry : Fin 3) :
    ∃ ca cb cd : Fin 3, ca ≠ cb ∧ ca ≠ cd ∧ cb ≠ cd ∧
      Equiv.swap ra ca rx ≠ Equiv.swap rb cb ry := by
  revert ra rb rx ry; decide

private lemma fin3_swap_ne_of_one (ra rx ry : Fin 3) :
    ∃ ca cb cd : Fin 3, ca ≠ cb ∧ ca ≠ cd ∧ cb ≠ cd ∧
      Equiv.swap ra ca rx ≠ ry := by
  revert ra rx ry; decide

private lemma fin3_exists_swap_eq_of_two_ne (ra rb ru rv : Fin 3) (hne : ra ≠ ru ∨ rb ≠ rv) :
    ∃ ca cb cd : Fin 3, ca ≠ cb ∧ ca ≠ cd ∧ cb ≠ cd ∧
      Equiv.swap ra ca ru = Equiv.swap rb cb rv := by
  revert ra rb ru rv; decide

private lemma fin3_exists_swap_eq_of_one (ra ru : Fin 3) :
    ∃ ca cb cd : Fin 3, ca ≠ cb ∧ ca ≠ cd ∧ cb ≠ cd ∧
      Equiv.swap ra ca ru = ru := by
  revert ra ru; decide

private lemma fin3_eq_or_eq_of_ne (q cu cv cw : Fin 3)
    (huv : cu ≠ cv) (huw : cu ≠ cw) (hvw : cv ≠ cw) (hqw : q ≠ cw) :
    q = cu ∨ q = cv := by
  revert q cu cv cw; decide

private lemma exists_rainbow_three_coloring_ne {V : Type*} :
    ∀ (k : ℕ) (G : Hypergraph V), G.IsUniform 3 → G.IsAcyclic →
      ∀ (hEfin : E(G).Finite), hEfin.toFinset.card = k →
      ∀ {x y : V}, x ≠ y → ∃ r : V → Fin 3, IsRainbowThreeColoring G r ∧ r x ≠ r y
  | 0, G, _, _, hEfin, hk, x, y, hxy => by
    classical
    refine ⟨fun v ↦ if v = x then 0 else 1, fun e he ↦ ?_, by simp [hxy.symm]⟩
    have hemp : hEfin.toFinset = ∅ := Finset.card_eq_zero.mp hk
    have hmem : e ∈ hEfin.toFinset := hEfin.mem_toFinset.mpr he
    rw [hemp] at hmem; simp at hmem
  | k + 1, G, hu3, hAcyc, hEfin, hk, x, y, hxy => by
    classical
    obtain ⟨e, he_fin⟩ := Finset.card_pos.mp (by omega : 0 < hEfin.toFinset.card)
    have he : e ∈ E(G) := hEfin.mem_toFinset.mp he_fin
    set G' := G.deleteEdge e
    have hAcyc' : G'.IsAcyclic := by
      rw [← Hypergraph.egirth_eq_top_iff_isAcyclic] at hAcyc ⊢
      exact top_unique
        (hAcyc ▸ Hypergraph.egirth_anti_of_isSubhypergraph (G.isSubhypergraph_deleteEdge e))
    have hEfin' : E(G').Finite := hEfin.subset fun _ hf ↦ hf.1
    have hcard' : hEfin'.toFinset.card = k := by
      have heq : hEfin'.toFinset = hEfin.toFinset.erase e := by
        ext f; simp [G', Hypergraph.deleteEdge_edgeSet, and_comm]
      rw [heq, Finset.card_erase_of_mem he_fin, hk]; omega
    obtain ⟨r', hr', hrxy⟩ :=
      exists_rainbow_three_coloring_ne k G' (hu3.deleteEdges {e}) hAcyc' hEfin' hcard' hxy
    have heFin : e.Finite := hu3.finite_of_mem he
    obtain ⟨a, b, d, hab, had, hbd, heqFin⟩ := Finset.card_eq_three.mp
      ((Set.ncard_eq_toFinset_card e heFin).symm.trans (hu3.ncard_eq he))
    have heq_set : ({a, b, d} : Set V) = e := by
      have : (({a, b, d} : Finset V) : Set V) = (heFin.toFinset : Set V) := congrArg _ heqFin.symm
      simpa [Set.Finite.coe_toFinset] using this
    let mkR : Fin 3 → Fin 3 → Fin 3 → (V → Fin 3) := fun ca cb cd v ↦
      if v ∈ G'.componentOf a then Equiv.swap (r' a) ca (r' v)
      else if v ∈ G'.componentOf b then Equiv.swap (r' b) cb (r' v)
      else if v ∈ G'.componentOf d then Equiv.swap (r' d) cd (r' v)
      else r' v
    have hperm_same : ∀ (ca cb cd : Fin 3),
        (∀ S ∈ ({G'.componentOf a, G'.componentOf b, G'.componentOf d} : Finset (Set V)),
          (x ∈ S ↔ y ∈ S)) → mkR ca cb cd x ≠ mkR ca cb cd y := by
      intro ca cb cd hsame
      have ha : x ∈ G'.componentOf a ↔ y ∈ G'.componentOf a := hsame _ (by simp)
      have hb : x ∈ G'.componentOf b ↔ y ∈ G'.componentOf b := hsame _ (by simp)
      have hd : x ∈ G'.componentOf d ↔ y ∈ G'.componentOf d := hsame _ (by simp)
      dsimp only [mkR]
      by_cases hxa : x ∈ G'.componentOf a
      · have hya : y ∈ G'.componentOf a := ha.mp hxa
        simp only [hxa, hya, ↓reduceIte]
        exact fun h ↦ hrxy ((Equiv.swap (r' a) ca).injective h)
      · have hya : y ∉ G'.componentOf a := mt ha.mpr hxa
        simp only [hxa, hya, ↓reduceIte]
        by_cases hxb : x ∈ G'.componentOf b
        · have hyb : y ∈ G'.componentOf b := hb.mp hxb
          simp only [hxb, hyb, ↓reduceIte]
          exact fun h ↦ hrxy ((Equiv.swap (r' b) cb).injective h)
        · have hyb : y ∉ G'.componentOf b := mt hb.mpr hxb
          simp only [hxb, hyb, ↓reduceIte]
          by_cases hxd : x ∈ G'.componentOf d
          · have hyd : y ∈ G'.componentOf d := hd.mp hxd
            simp only [hxd, hyd, ↓reduceIte]
            exact fun h ↦ hrxy ((Equiv.swap (r' d) cd).injective h)
          · have hyd : y ∉ G'.componentOf d := mt hd.mpr hxd
            simp only [hxd, hyd, ↓reduceIte]
            exact hrxy
    by_cases hsame :
        ∀ S ∈ ({G'.componentOf a, G'.componentOf b, G'.componentOf d} : Finset (Set V)),
          (x ∈ S ↔ y ∈ S)
    · exact ⟨mkR 0 1 2,
        rainbow_permute_step hAcyc he r' hr' hab had hbd heq_set 0 1 2
          (by decide) (by decide) (by decide),
        hperm_same 0 1 2 hsame⟩
    · have hex_col : ∃ (ca cb cd : Fin 3),
          ca ≠ cb ∧ ca ≠ cd ∧ cb ≠ cd ∧ mkR ca cb cd x ≠ mkR ca cb cd y := by
        push Not at hsame
        obtain ⟨S, hS, hdiff⟩ := hsame
        have hdiff_region :
            ¬ ((x ∈ G'.componentOf a ↔ y ∈ G'.componentOf a) ∧
               (x ∈ G'.componentOf b ↔ y ∈ G'.componentOf b) ∧
               (x ∈ G'.componentOf d ↔ y ∈ G'.componentOf d)) := by
          rintro ⟨ha, hb, hd⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hS
          rcases hS with rfl | rfl | rfl <;> tauto
        have hd_a := hAcyc.disjoint_componentOf_deleteEdge he
          (heq_set ▸ by simp : a ∈ e) (heq_set ▸ by simp : b ∈ e) hab
        have hd_ad := hAcyc.disjoint_componentOf_deleteEdge he
          (heq_set ▸ by simp : a ∈ e) (heq_set ▸ by simp : d ∈ e) had
        have hd_bd := hAcyc.disjoint_componentOf_deleteEdge he
          (heq_set ▸ by simp : b ∈ e) (heq_set ▸ by simp : d ∈ e) hbd
        have hcases : ∀ z : V,
            (z ∈ G'.componentOf a ∧ z ∉ G'.componentOf b ∧ z ∉ G'.componentOf d) ∨
            (z ∉ G'.componentOf a ∧ z ∈ G'.componentOf b ∧ z ∉ G'.componentOf d) ∨
            (z ∉ G'.componentOf a ∧ z ∉ G'.componentOf b ∧ z ∈ G'.componentOf d) ∨
            (z ∉ G'.componentOf a ∧ z ∉ G'.componentOf b ∧ z ∉ G'.componentOf d) := by
          intro z
          by_cases za : z ∈ G'.componentOf a
          · exact Or.inl ⟨za, Set.disjoint_left.mp hd_a za, Set.disjoint_left.mp hd_ad za⟩
          · by_cases zb : z ∈ G'.componentOf b
            · exact Or.inr (Or.inl ⟨za, zb, Set.disjoint_left.mp hd_bd zb⟩)
            · by_cases zd : z ∈ G'.componentOf d
              · exact Or.inr (Or.inr (Or.inl ⟨za, zb, zd⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨za, zb, zd⟩))
        dsimp only [mkR]
        rcases hcases x with ⟨xa, xb, xd⟩ | ⟨xa, xb, xd⟩ | ⟨xa, xb, xd⟩ | ⟨xa, xb, xd⟩ <;>
          rcases hcases y with ⟨ya, yb, yd⟩ | ⟨ya, yb, yd⟩ | ⟨ya, yb, yd⟩ | ⟨ya, yb, yd⟩ <;>
          simp only [xa, xb, xd, ya, yb, yd, ↓reduceIte]
        · exact (hdiff_region ⟨iff_of_true xa ya, iff_of_false xb yb, iff_of_false xd yd⟩).elim
        · exact fin3_swap_ne_of_two (r' a) (r' b) (r' x) (r' y)
        · obtain ⟨ca, cd, cb, h1, h2, h3, hne⟩ :=
            fin3_swap_ne_of_two (r' a) (r' d) (r' x) (r' y)
          exact ⟨ca, cb, cd, h2, h1, h3.symm, hne⟩
        · exact fin3_swap_ne_of_one (r' a) (r' x) (r' y)
        · obtain ⟨cb, ca, cd, h1, h2, h3, hne⟩ :=
            fin3_swap_ne_of_two (r' b) (r' a) (r' x) (r' y)
          exact ⟨ca, cb, cd, h1.symm, h3, h2, hne⟩
        · exact (hdiff_region ⟨iff_of_false xa ya, iff_of_true xb yb, iff_of_false xd yd⟩).elim
        · obtain ⟨cb, cd, ca, h1, h2, h3, hne⟩ :=
            fin3_swap_ne_of_two (r' b) (r' d) (r' x) (r' y)
          exact ⟨ca, cb, cd, h2.symm, h3.symm, h1, hne⟩
        · obtain ⟨cb, ca, cd, h1, h2, h3, hne⟩ := fin3_swap_ne_of_one (r' b) (r' x) (r' y)
          exact ⟨ca, cb, cd, h1.symm, h3, h2, hne⟩
        · obtain ⟨cd, ca, cb, h1, h2, h3, hne⟩ :=
            fin3_swap_ne_of_two (r' d) (r' a) (r' x) (r' y)
          exact ⟨ca, cb, cd, h3, h1.symm, h2.symm, hne⟩
        · obtain ⟨cd, cb, ca, h1, h2, h3, hne⟩ :=
            fin3_swap_ne_of_two (r' d) (r' b) (r' x) (r' y)
          exact ⟨ca, cb, cd, h3.symm, h2.symm, h1.symm, hne⟩
        · exact (hdiff_region ⟨iff_of_false xa ya, iff_of_false xb yb, iff_of_true xd yd⟩).elim
        · obtain ⟨cd, ca, cb, h1, h2, h3, hne⟩ := fin3_swap_ne_of_one (r' d) (r' x) (r' y)
          exact ⟨ca, cb, cd, h3, h1.symm, h2.symm, hne⟩
        · obtain ⟨ca, cb, cd, h1, h2, h3, hne⟩ := fin3_swap_ne_of_one (r' a) (r' y) (r' x)
          exact ⟨ca, cb, cd, h1, h2, h3, hne.symm⟩
        · obtain ⟨cb, ca, cd, h1, h2, h3, hne⟩ := fin3_swap_ne_of_one (r' b) (r' y) (r' x)
          exact ⟨ca, cb, cd, h1.symm, h3, h2, hne.symm⟩
        · obtain ⟨cd, ca, cb, h1, h2, h3, hne⟩ := fin3_swap_ne_of_one (r' d) (r' y) (r' x)
          exact ⟨ca, cb, cd, h3, h1.symm, h2.symm, hne.symm⟩
        · exact (hdiff_region ⟨iff_of_false xa ya, iff_of_false xb yb, iff_of_false xd yd⟩).elim
      obtain ⟨ca, cb, cd, hcab, hcad, hcbd, hneq⟩ := hex_col
      exact ⟨mkR ca cb cd,
        rainbow_permute_step hAcyc he r' hr' hab had hbd heq_set ca cb cd hcab hcad hcbd,
        hneq⟩

private lemma exists_rainbow_three_coloring_eq {V : Type*} :
    ∀ (k : ℕ) (G : Hypergraph V), G.IsUniform 3 → G.IsAcyclic →
      ∀ (hEfin : E(G).Finite), hEfin.toFinset.card = k →
      ∀ {u v : V}, (∀ e ∈ E(G), ¬ ({u, v} : Set V) ⊆ e) →
      ∃ r : V → Fin 3, IsRainbowThreeColoring G r ∧ r u = r v
  | 0, G, _, _, hEfin, hk, u, v, _ => by
    classical
    refine ⟨fun _ ↦ 0, fun e he ↦ ?_, rfl⟩
    have hemp : hEfin.toFinset = ∅ := Finset.card_eq_zero.mp hk
    have hmem : e ∈ hEfin.toFinset := hEfin.mem_toFinset.mpr he
    rw [hemp] at hmem; simp at hmem
  | k + 1, G, hu3, hAcyc, hEfin, hk, u, v, hnot2 => by
    classical
    obtain ⟨e, he_fin⟩ := Finset.card_pos.mp (by omega : 0 < hEfin.toFinset.card)
    have he : e ∈ E(G) := hEfin.mem_toFinset.mp he_fin
    set G' := G.deleteEdge e
    have hAcyc' : G'.IsAcyclic := by
      rw [← Hypergraph.egirth_eq_top_iff_isAcyclic] at hAcyc ⊢
      exact top_unique
        (hAcyc ▸ Hypergraph.egirth_anti_of_isSubhypergraph (G.isSubhypergraph_deleteEdge e))
    have hEfin' : E(G').Finite := hEfin.subset fun _ hf ↦ hf.1
    have hcard' : hEfin'.toFinset.card = k := by
      have heq : hEfin'.toFinset = hEfin.toFinset.erase e := by
        ext f; simp [G', Hypergraph.deleteEdge_edgeSet, and_comm]
      rw [heq, Finset.card_erase_of_mem he_fin, hk]; omega
    obtain ⟨r', hr', hruv⟩ :=
      exists_rainbow_three_coloring_eq k G' (hu3.deleteEdges {e}) hAcyc' hEfin' hcard'
        (fun f hf ↦ hnot2 f hf.1)
    have heFin : e.Finite := hu3.finite_of_mem he
    obtain ⟨a, b, d, hab, had, hbd, heqFin⟩ := Finset.card_eq_three.mp
      ((Set.ncard_eq_toFinset_card e heFin).symm.trans (hu3.ncard_eq he))
    have heq_set : ({a, b, d} : Set V) = e := by
      have : (({a, b, d} : Finset V) : Set V) = (heFin.toFinset : Set V) := congrArg _ heqFin.symm
      simpa [Set.Finite.coe_toFinset] using this
    let mkR : (V → Fin 3) → Fin 3 → Fin 3 → Fin 3 → (V → Fin 3) := fun r ca cb cd z ↦
      if z ∈ G'.componentOf a then Equiv.swap (r a) ca (r z)
      else if z ∈ G'.componentOf b then Equiv.swap (r b) cb (r z)
      else if z ∈ G'.componentOf d then Equiv.swap (r d) cd (r z)
      else r z
    have hmkR_a : ∀ r ca cb cd z, z ∈ G'.componentOf a →
        mkR r ca cb cd z = Equiv.swap (r a) ca (r z) := fun r ca cb cd z h ↦ by
      dsimp only [mkR]; split_ifs; rfl
    have hmkR_b : ∀ r ca cb cd z, z ∉ G'.componentOf a → z ∈ G'.componentOf b →
        mkR r ca cb cd z = Equiv.swap (r b) cb (r z) := fun r ca cb cd z h1 h2 ↦ by
      dsimp only [mkR]; split_ifs; rfl
    have hmkR_d : ∀ r ca cb cd z, z ∉ G'.componentOf a → z ∉ G'.componentOf b →
        z ∈ G'.componentOf d → mkR r ca cb cd z = Equiv.swap (r d) cd (r z) :=
      fun r ca cb cd z h1 h2 h3 ↦ by dsimp only [mkR]; split_ifs; rfl
    have hmkR_o : ∀ r ca cb cd z, z ∉ G'.componentOf a → z ∉ G'.componentOf b →
        z ∉ G'.componentOf d → mkR r ca cb cd z = r z :=
      fun r ca cb cd z h1 h2 h3 ↦ by dsimp only [mkR]; split_ifs; rfl
    have hd_ab :=
      hAcyc.disjoint_componentOf_deleteEdge he (heq_set ▸ by simp) (heq_set ▸ by simp) hab
    have hd_ad :=
      hAcyc.disjoint_componentOf_deleteEdge he (heq_set ▸ by simp) (heq_set ▸ by simp) had
    have hd_bd :=
      hAcyc.disjoint_componentOf_deleteEdge he (heq_set ▸ by simp) (heq_set ▸ by simp) hbd
    have hcases : ∀ z : V,
        (z ∈ G'.componentOf a ∧ z ∉ G'.componentOf b ∧ z ∉ G'.componentOf d) ∨
        (z ∉ G'.componentOf a ∧ z ∈ G'.componentOf b ∧ z ∉ G'.componentOf d) ∨
        (z ∉ G'.componentOf a ∧ z ∉ G'.componentOf b ∧ z ∈ G'.componentOf d) ∨
        (z ∉ G'.componentOf a ∧ z ∉ G'.componentOf b ∧ z ∉ G'.componentOf d) := fun z ↦ by
      by_cases za : z ∈ G'.componentOf a
      · exact Or.inl ⟨za, Set.disjoint_left.mp hd_ab za, Set.disjoint_left.mp hd_ad za⟩
      · by_cases zb : z ∈ G'.componentOf b
        · exact Or.inr (Or.inl ⟨za, zb, Set.disjoint_left.mp hd_bd zb⟩)
        · by_cases zd : z ∈ G'.componentOf d
          · exact Or.inr (Or.inr (Or.inl ⟨za, zb, zd⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨za, zb, zd⟩))
    have hne_col : ∀ {x y : V}, x ≠ y →
        ∃ r₁ : V → Fin 3, IsRainbowThreeColoring G' r₁ ∧ r₁ y ≠ r₁ x := by
      intro x y hxy
      obtain ⟨r₁, hr₁, hne1⟩ := exists_rainbow_three_coloring_ne
        k G' (hu3.deleteEdges {e}) hAcyc' hEfin' hcard' hxy
      exact ⟨r₁, hr₁, hne1.symm⟩
    have hpair : ∀ x y : V, ({x, y} : Set V) ⊆ e →
        ∃ (r₁ : V → Fin 3) (cx cy cz : Fin 3), IsRainbowThreeColoring G' r₁ ∧
          cx ≠ cy ∧ cx ≠ cz ∧ cy ≠ cz ∧
          Equiv.swap (r₁ x) cx (r₁ u) = Equiv.swap (r₁ y) cy (r₁ v) := by
      intro x y hsub
      have hne_uv :
          ∃ r₁ : V → Fin 3, IsRainbowThreeColoring G' r₁ ∧ (r₁ x ≠ r₁ u ∨ r₁ y ≠ r₁ v) := by
        by_cases hux : u ≠ x
        · obtain ⟨r₁, hr₁, h⟩ := hne_col hux; exact ⟨r₁, hr₁, Or.inl h⟩
        · have hvy : v ≠ y := fun hvy_eq ↦ hnot2 e he fun z hz ↦ by
            push Not at hux; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl
            · exact hux ▸ hsub (by simp)
            · exact hvy_eq ▸ hsub (by simp)
          obtain ⟨r₁, hr₁, h⟩ := hne_col hvy; exact ⟨r₁, hr₁, Or.inr h⟩
      obtain ⟨r₁, hr₁, hne1⟩ := hne_uv
      obtain ⟨cx, cy, cz, h1, h2, h3, heq⟩ :=
        fin3_exists_swap_eq_of_two_ne (r₁ x) (r₁ y) (r₁ u) (r₁ v) hne1
      exact ⟨r₁, cx, cy, cz, hr₁, h1, h2, h3, heq⟩
    have hsub_e : ∀ x y : V, x ∈ ({a, b, d} : Set V) → y ∈ ({a, b, d} : Set V) →
        ({x, y} : Set V) ⊆ e := fun x y hx hy z hz ↦ by
      rw [← heq_set]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> assumption
    have hex_col : ∃ (r₁ : V → Fin 3) (ca cb cd : Fin 3),
        IsRainbowThreeColoring G' r₁ ∧ ca ≠ cb ∧ ca ≠ cd ∧ cb ≠ cd ∧
          mkR r₁ ca cb cd u = mkR r₁ ca cb cd v := by
      rcases hcases u with ⟨ua, ub, ud⟩ | ⟨ua, ub, ud⟩ | ⟨ua, ub, ud⟩ | ⟨ua, ub, ud⟩ <;>
        rcases hcases v with ⟨va, vb, vd⟩ | ⟨va, vb, vd⟩ | ⟨va, vb, vd⟩ | ⟨va, vb, vd⟩
      · exact ⟨r', 0, 1, 2, hr', by decide, by decide, by decide, by
          rw [hmkR_a _ _ _ _ u ua, hmkR_a _ _ _ _ v va, hruv]⟩
      · obtain ⟨r₁, ca, cb, cd, hr₁, h1, h2, h3, heq⟩ := hpair a b (hsub_e a b (by simp) (by simp))
        exact ⟨r₁, ca, cb, cd, hr₁, h1, h2, h3, by
          rw [hmkR_a _ _ _ _ u ua, hmkR_b _ _ _ _ v va vb, heq]⟩
      · obtain ⟨r₁, ca, cd, cb, hr₁, h1, h2, h3, heq⟩ := hpair a d (hsub_e a d (by simp) (by simp))
        exact ⟨r₁, ca, cb, cd, hr₁, h2, h1, h3.symm, by
          rw [hmkR_a _ _ _ _ u ua, hmkR_d _ _ _ _ v va vb vd, heq]⟩
      · obtain ⟨ca, cb, cd, h1, h2, h3, heq⟩ := fin3_exists_swap_eq_of_one (r' a) (r' u)
        exact ⟨r', ca, cb, cd, hr', h1, h2, h3, by
          rw [hmkR_a _ _ _ _ u ua, hmkR_o _ _ _ _ v va vb vd, ← hruv, heq]⟩
      · obtain ⟨r₁, cb, ca, cd, hr₁, h1, h2, h3, heq⟩ := hpair b a (hsub_e b a (by simp) (by simp))
        exact ⟨r₁, ca, cb, cd, hr₁, h1.symm, h3, h2, by
          rw [hmkR_b _ _ _ _ u ua ub, hmkR_a _ _ _ _ v va, heq]⟩
      · exact ⟨r', 0, 1, 2, hr', by decide, by decide, by decide, by
          rw [hmkR_b _ _ _ _ u ua ub, hmkR_b _ _ _ _ v va vb, hruv]⟩
      · obtain ⟨r₁, cb, cd, ca, hr₁, h1, h2, h3, heq⟩ := hpair b d (hsub_e b d (by simp) (by simp))
        exact ⟨r₁, ca, cb, cd, hr₁, h2.symm, h3.symm, h1, by
          rw [hmkR_b _ _ _ _ u ua ub, hmkR_d _ _ _ _ v va vb vd, heq]⟩
      · obtain ⟨cb, ca, cd, h1, h2, h3, heq⟩ := fin3_exists_swap_eq_of_one (r' b) (r' u)
        exact ⟨r', ca, cb, cd, hr', h1.symm, h3, h2, by
          rw [hmkR_b _ _ _ _ u ua ub, hmkR_o _ _ _ _ v va vb vd, ← hruv, heq]⟩
      · obtain ⟨r₁, cd, ca, cb, hr₁, h1, h2, h3, heq⟩ := hpair d a (hsub_e d a (by simp) (by simp))
        exact ⟨r₁, ca, cb, cd, hr₁, h3, h1.symm, h2.symm, by
          rw [hmkR_d _ _ _ _ u ua ub ud, hmkR_a _ _ _ _ v va, heq]⟩
      · obtain ⟨r₁, cd, cb, ca, hr₁, h1, h2, h3, heq⟩ := hpair d b (hsub_e d b (by simp) (by simp))
        exact ⟨r₁, ca, cb, cd, hr₁, h3.symm, h2.symm, h1.symm, by
          rw [hmkR_d _ _ _ _ u ua ub ud, hmkR_b _ _ _ _ v va vb, heq]⟩
      · exact ⟨r', 0, 1, 2, hr', by decide, by decide, by decide, by
          rw [hmkR_d _ _ _ _ u ua ub ud, hmkR_d _ _ _ _ v va vb vd, hruv]⟩
      · obtain ⟨cd, ca, cb, h1, h2, h3, heq⟩ := fin3_exists_swap_eq_of_one (r' d) (r' u)
        exact ⟨r', ca, cb, cd, hr', h3, h1.symm, h2.symm, by
          rw [hmkR_d _ _ _ _ u ua ub ud, hmkR_o _ _ _ _ v va vb vd, ← hruv, heq]⟩
      · obtain ⟨ca, cb, cd, h1, h2, h3, heq⟩ := fin3_exists_swap_eq_of_one (r' a) (r' u)
        exact ⟨r', ca, cb, cd, hr', h1, h2, h3, by
          rw [hmkR_o _ _ _ _ u ua ub ud, hmkR_a _ _ _ _ v va, ← hruv, heq]⟩
      · obtain ⟨cb, ca, cd, h1, h2, h3, heq⟩ := fin3_exists_swap_eq_of_one (r' b) (r' u)
        exact ⟨r', ca, cb, cd, hr', h1.symm, h3, h2, by
          rw [hmkR_o _ _ _ _ u ua ub ud, hmkR_b _ _ _ _ v va vb, ← hruv, heq]⟩
      · obtain ⟨cd, ca, cb, h1, h2, h3, heq⟩ := fin3_exists_swap_eq_of_one (r' d) (r' u)
        exact ⟨r', ca, cb, cd, hr', h3, h1.symm, h2.symm, by
          rw [hmkR_o _ _ _ _ u ua ub ud, hmkR_d _ _ _ _ v va vb vd, ← hruv, heq]⟩
      · exact ⟨r', 0, 1, 2, hr', by decide, by decide, by decide, by
          rw [hmkR_o _ _ _ _ u ua ub ud, hmkR_o _ _ _ _ v va vb vd, hruv]⟩
    obtain ⟨r₁, ca, cb, cd, hr₁, hcab, hcad, hcbd, hok⟩ := hex_col
    exact ⟨mkR r₁ ca cb cd,
      rainbow_permute_step hAcyc he r₁ hr₁ hab had hbd heq_set ca cb cd hcab hcad hcbd,
      hok⟩

end AcyclicRainbow

/-! ### Ideal-Quotient Embedding of Finite Subalgebras into $S_c(abc)^I / J$ -/

section SubalgebraQuotientEmbedding

private noncomputable def hgcVertsOf {V : Type*} (H : Hypergraph V) : HGCritElem V → Finset V
  | .zero | .omega => ∅
  | .vert v => {v}
  | .comp w => by
      classical
      exact if h : ∃ u v : V, ({u, v, w} : Set V) ∈ E(H) then
        {h.choose, h.choose_spec.choose} else ∅

private lemma card_hgcVertsOf_le_two {V : Type*} (H : Hypergraph V) (x : HGCritElem V) :
    (hgcVertsOf H x).card ≤ 2 := by
  classical
  cases x with
  | zero | omega | vert _ => simp [hgcVertsOf]
  | comp w =>
    dsimp only [hgcVertsOf]; split_ifs
    · exact Finset.card_le_two
    · simp

private noncomputable def hgcSubalgebraOfFinset {V : Type*} (H : Hypergraph V) [DecidableEq V]
    (hu3 : H.IsUniform 3) (hlin : H.IsLinear) (U : Finset V) :
    @addIdempSemiring.Substructure (HGCritElem V)
      (@AddIdempSemiring.toStructure _ (instAddIdempSemiringHGCrit H hu3 hlin)) :=
  let instAI : AddIdempSemiring (HGCritElem V) := instAddIdempSemiringHGCrit H hu3 hlin
  { carrier := {x : HGCritElem V |
      x = .zero ∨ x = .omega ∨ (∃ u ∈ U, x = .vert u) ∨
        (∃ w : V, x = .comp w ∧ ∃ u ∈ U, ∃ v ∈ U, ({u, v, w} : Set V) ∈ E(H))}
    fun_mem := fun {_} f xs hxs ↦ by
      cases f with
      | add =>
        change (if xs 0 = xs 1 then xs 0 else .zero) ∈ _
        split_ifs
        · exact hxs 0
        · exact Or.inl rfl
      | mul =>
        change hgcMul H (xs 0) (xs 1) ∈ _
        rcases hxs 0 with h0 | h0 | ⟨u, hu, h0⟩ | ⟨w, h0, _⟩ <;>
          rcases hxs 1 with h1 | h1 | ⟨v, hv, h1⟩ | ⟨w', h1, _⟩ <;>
          rw [h0, h1]
        all_goals first
          | exact Or.inl rfl
          | (rw [hgcMul_comp_vert]; split_ifs
             · exact Or.inr (Or.inl rfl)
             · exact Or.inl rfl)
          | (rw [hgcMul_vert_comp]; split_ifs
             · exact Or.inr (Or.inl rfl)
             · exact Or.inl rfl)
          | (rw [hgcMul_vert_vert]; split_ifs with huv
             · exact Or.inr (Or.inr (Or.inr ⟨huv.2.choose, rfl, u, hu, v, hv, huv.2.choose_spec⟩))
             · exact Or.inl rfl) }

private lemma hgcSubalgebraOfFinset_mem_variety
    {𝒱 : Set (Bundled.{0} addIdempSemiring.Structure)} (hVar : IsEquationalVariety 𝒱)
    (hScABC : AddIdempSemiring.bundled AddIdempSemiring.ScABC ∈ 𝒱)
    {V : Type} [DecidableEq V] {H : Hypergraph V}
    (hu3 : H.IsUniform 3) (hlin : H.IsLinear) (hEfin : E(H).Finite)
    {n : ℕ} (hn : 2 ≤ n) (hgirth : ((3 * (3 * n).choose 2 : ℕ) : ℕ∞) < H.egirth)
    {U : Finset V} (hU : U.card ≤ 3 * n) :
    Bundled.of (c := addIdempSemiring.Structure) (hgcSubalgebraOfFinset H hu3 hlin U) ∈ 𝒱 := by
  classical
  have : DecidableEq (Fin 3) := inferInstance
  let instAI : AddIdempSemiring (HGCritElem V) := instAddIdempSemiringHGCrit H hu3 hlin
  have hcl := isEquationalVariety_iff_closed.mp hVar
  set H₂ := H.edgeInduce (twoInterEdgeSet H U)
  have hAcyc₂ : H₂.IsAcyclic := isAcyclic_edgeInduce_twoInter hu3 hEfin hn hgirth hU
  have hu3₂ : H₂.IsUniform 3 := hu3.edgeInduce _
  have hEfin₂ : E(H₂).Finite := hEfin.subset fun _ he ↦ he.2
  let I : Type := {r : V → Fin 3 // IsRainbowThreeColoring H₂ r}
  have hI_ne : Nonempty I := by
    by_cases hV2 : ∃ x y : V, x ≠ y
    · obtain ⟨x, y, hxy⟩ := hV2
      obtain ⟨r, hr, _⟩ := exists_rainbow_three_coloring_ne
        hEfin₂.toFinset.card H₂ hu3₂ hAcyc₂ hEfin₂ rfl hxy
      exact ⟨⟨r, hr⟩⟩
    · push Not at hV2
      refine ⟨⟨fun _ ↦ 0, fun e he ↦ ?_⟩⟩
      have hcard := hu3₂.ncard_eq he
      have hle : e.ncard ≤ 1 :=
        (Set.ncard_le_one (hu3₂.finite_of_mem he)).mpr fun a _ b _ ↦ hV2 a b
      omega
  let K : Type := I → AddIdempSemiring.ScABC
  let JK : Set K := {f : K | ∃ i : I, f i = 0}
  have hJK : AddIdempSemiring.IsIdealFilter JK :=
    { nonempty := ⟨0, Classical.arbitrary I, rfl⟩
      mul_mem_left := fun g _ ⟨i, hi⟩ ↦ ⟨i, by change g i * _ = 0; rw [hi, mul_zero]⟩
      mul_mem_right := fun _ ⟨i, hi⟩ g ↦ ⟨i, by change _ * g i = 0; rw [hi, zero_mul]⟩
      add_mem_right := fun _ ⟨i, hi⟩ g ↦
        ⟨i, by
          change _ + g i = 0
          rw [hi, ← AddIdempSemiring.ScABC.flatZero_eq, AddIdempSemiring.flatZero_add]⟩ }
  let raw : HGCritElem V → K
    | .zero => fun _ ↦ 0
    | .omega => fun _ ↦ AddIdempSemiring.ScABC.abc
    | .vert u => fun r ↦ AddIdempSemiring.ScABC.ofFinset {r.1 u} (by simp)
    | .comp w => fun r ↦ AddIdempSemiring.ScABC.ofFinset (Finset.univ \ {r.1 w}) (by
        have hc : (Finset.univ \ ({r.1 w} : Finset (Fin 3))).card = 2 := by
          rw [Finset.card_sdiff]; simp
        exact Finset.card_pos.mp (by omega))
  have hraw_notMem_JK : ∀ x : HGCritElem V, x ≠ .zero → raw x ∉ JK := by
    intro x hx ⟨r, hr⟩
    cases x with
    | zero => exact (hx rfl).elim
    | omega =>
      exact AddIdempSemiring.ScABC.ofFinset_ne_zero _ _
        (AddIdempSemiring.ScABC.abc_eq_ofFinset_univ.symm.trans hr)
    | vert u => exact AddIdempSemiring.ScABC.ofFinset_ne_zero _ _ hr
    | comp w => exact AddIdempSemiring.ScABC.ofFinset_ne_zero _ _ hr
  have hzero_ne : ∀ z : HGCritElem V, z ≠ .zero → raw .zero ≠ raw z := fun z hz h ↦
    hraw_notMem_JK z hz ⟨Classical.arbitrary I, congrFun h.symm (Classical.arbitrary I)⟩
  have hraw_inj : Function.Injective raw := fun x y hxy ↦ by
    cases x with
    | zero =>
      cases y with
      | zero => rfl
      | omega => exact (hzero_ne .omega (fun h ↦ by cases h) hxy).elim
      | vert v => exact (hzero_ne (.vert v) (fun h ↦ by cases h) hxy).elim
      | comp w => exact (hzero_ne (.comp w) (fun h ↦ by cases h) hxy).elim
    | omega =>
      cases y with
      | zero => exact (hzero_ne .omega (fun h ↦ by cases h) hxy.symm).elim
      | omega => rfl
      | vert v =>
        have h0 := congrFun hxy (Classical.arbitrary I)
        dsimp only [raw] at h0
        rw [AddIdempSemiring.ScABC.abc_eq_ofFinset_univ,
          AddIdempSemiring.ScABC.ofFinset_inj] at h0
        have hc := congrArg Finset.card h0; simp at hc
      | comp w =>
        have h0 := congrFun hxy (Classical.arbitrary I)
        dsimp only [raw] at h0
        rw [AddIdempSemiring.ScABC.abc_eq_ofFinset_univ,
          AddIdempSemiring.ScABC.ofFinset_inj] at h0
        have hc := congrArg Finset.card h0
        rw [Finset.card_sdiff] at hc; simp at hc
    | vert u =>
      cases y with
      | zero => exact (hzero_ne (.vert u) (fun h ↦ by cases h) hxy.symm).elim
      | omega =>
        have h0 := congrFun hxy (Classical.arbitrary I)
        dsimp only [raw] at h0
        rw [AddIdempSemiring.ScABC.abc_eq_ofFinset_univ,
          AddIdempSemiring.ScABC.ofFinset_inj] at h0
        have hc := congrArg Finset.card h0; simp at hc
      | comp w =>
        have h0 := congrFun hxy (Classical.arbitrary I)
        dsimp only [raw] at h0
        rw [AddIdempSemiring.ScABC.ofFinset_inj] at h0
        have hc := congrArg Finset.card h0
        rw [Finset.card_sdiff] at hc; simp at hc
      | vert v =>
        by_cases huv : u = v; · rw [huv]
        · obtain ⟨r, hr, hrne⟩ := exists_rainbow_three_coloring_ne
            hEfin₂.toFinset.card H₂ hu3₂ hAcyc₂ hEfin₂ rfl huv
          have h0 := congrFun hxy ⟨r, hr⟩
          dsimp only [raw] at h0
          rw [AddIdempSemiring.ScABC.ofFinset_inj, Finset.singleton_inj] at h0
          exact (hrne h0).elim
    | comp w =>
      cases y with
      | zero => exact (hzero_ne (.comp w) (fun h ↦ by cases h) hxy.symm).elim
      | omega =>
        have h0 := congrFun hxy (Classical.arbitrary I)
        dsimp only [raw] at h0
        rw [AddIdempSemiring.ScABC.abc_eq_ofFinset_univ,
          AddIdempSemiring.ScABC.ofFinset_inj] at h0
        have hc := congrArg Finset.card h0
        rw [Finset.card_sdiff] at hc; simp at hc
      | vert v =>
        have h0 := congrFun hxy (Classical.arbitrary I)
        dsimp only [raw] at h0
        rw [AddIdempSemiring.ScABC.ofFinset_inj] at h0
        have hc := congrArg Finset.card h0
        rw [Finset.card_sdiff] at hc; simp at hc
      | comp w' =>
        by_cases hww : w = w'; · rw [hww]
        · obtain ⟨r, hr, hrne⟩ := exists_rainbow_three_coloring_ne
            hEfin₂.toFinset.card H₂ hu3₂ hAcyc₂ hEfin₂ rfl hww
          have h0 := congrFun hxy ⟨r, hr⟩
          dsimp only [raw] at h0
          rw [AddIdempSemiring.ScABC.ofFinset_inj] at h0
          have hmem : r w ∈ Finset.univ \ ({r w'} : Finset (Fin 3)) := by
            simp [hrne]
          rw [← h0] at hmem
          simp at hmem
  let B : addIdempSemiring.Substructure (HGCritElem V) := hgcSubalgebraOfFinset H hu3 hlin U
  let qmk : K → AddIdempSemiring.IdealQuotient hJK :=
    @FirstOrder.Language.Congruence.quotMk _ _ (@AddIdempSemiring.toStructure K _)
      (AddIdempSemiring.idealCongruence hJK)
  let φ : B → AddIdempSemiring.IdealQuotient hJK := fun x ↦ qmk (raw x.1)
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    dsimp only [φ, qmk] at hxy
    rw [AddIdempSemiring.idealQuotMk_eq_iff hJK] at hxy
    rcases hxy with h | ⟨hx, hy⟩
    · exact Subtype.ext (hraw_inj h)
    · by_cases hx0 : x.1 = .zero
      · by_cases hy0 : y.1 = .zero
        · exact Subtype.ext (hx0.trans hy0.symm)
        · exact (hraw_notMem_JK y.1 hy0 hy).elim
      · exact (hraw_notMem_JK x.1 hx0 hx).elim
  have hφ_add : ∀ x y : B, φ (x + y) = qmk (raw x.1 + raw y.1) := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; rw [AddIdempSemiring.add_self, AddIdempSemiring.add_self]
    · have hval : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
      have hadd0 : (x + y).1 = .zero := by
        change (if x.1 = y.1 then x.1 else .zero) = .zero
        rw [ite_eq_right_iff.mpr fun h ↦ (hval h).elim]
      dsimp only [φ, qmk]
      rw [AddIdempSemiring.idealQuotMk_eq_iff hJK, hadd0]
      right
      refine ⟨⟨Classical.arbitrary I, rfl⟩, ?_⟩
      obtain ⟨r, hr⟩ := Function.ne_iff.mp (fun h ↦ hval (hraw_inj h))
      exact ⟨r, AddIdempSemiring.ScABC.add_eq_zero_of_ne hr⟩
  have hraw_omega_mul : ∀ (z : HGCritElem V) (i : I), raw .omega i * raw z i = 0 := fun z i ↦ by
    cases z with
    | zero => dsimp only [raw]; exact mul_zero _
    | omega =>
      dsimp only [raw]; rw [AddIdempSemiring.ScABC.abc_eq_ofFinset_univ,
        AddIdempSemiring.ScABC.ofFinset_mul_ofFinset_of_not_disjoint]
      exact fun h ↦ Finset.disjoint_left.mp h (Finset.mem_univ (0 : Fin 3)) (Finset.mem_univ 0)
    | vert v =>
      dsimp only [raw]; rw [AddIdempSemiring.ScABC.abc_eq_ofFinset_univ,
        AddIdempSemiring.ScABC.ofFinset_mul_ofFinset_of_not_disjoint]; simp
    | comp w =>
      dsimp only [raw]; rw [AddIdempSemiring.ScABC.abc_eq_ofFinset_univ,
        AddIdempSemiring.ScABC.ofFinset_mul_ofFinset_of_not_disjoint]
      intro hdisj
      have hle : (Finset.univ ∪ (Finset.univ \ ({i.1 w} : Finset (Fin 3)))).card ≤ 3 :=
        (Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin 3))
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff] at hle; simp at hle
  have hraw_mul_omega : ∀ (z : HGCritElem V) (i : I), raw z i * raw .omega i = 0 :=
    fun z i ↦ (mul_comm _ _).trans (hraw_omega_mul z i)
  have hφ_mul : ∀ x y : B, φ (x * y) = qmk (raw x.1 * raw y.1) := fun x y ↦ by
    dsimp only [φ, qmk]; rw [AddIdempSemiring.idealQuotMk_eq_iff hJK]
    by_cases hmul0 : (x * y).1 = .zero
    · right; rw [hmul0]; refine ⟨⟨Classical.arbitrary I, rfl⟩, ?_⟩
      rcases x.2 with hx0 | hxω | ⟨u, huU, hxu⟩ | ⟨w, hxw, _⟩
      · exact ⟨Classical.arbitrary I, by rw [hx0, Pi.mul_apply]; dsimp only [raw]; exact zero_mul _⟩
      · exact ⟨Classical.arbitrary I, by rw [hxω, Pi.mul_apply]; exact hraw_omega_mul y.1 _⟩
      · rcases y.2 with hy0 | hyω | ⟨v, hvU, hyv⟩ | ⟨w', hyw, _⟩
        · exact ⟨Classical.arbitrary I, by
            rw [hy0, Pi.mul_apply]; dsimp only [raw]; exact mul_zero _⟩
        · exact ⟨Classical.arbitrary I, by rw [hyω, Pi.mul_apply]; exact hraw_mul_omega x.1 _⟩
        · by_cases huv : u = v
          · refine ⟨Classical.arbitrary I, ?_⟩
            rw [hxu, hyv, huv, Pi.mul_apply]; dsimp only [raw]
            rw [AddIdempSemiring.ScABC.ofFinset_mul_ofFinset_of_not_disjoint]; simp
          · have hnoE : ∀ e ∈ E(H₂), ¬ ({u, v} : Set V) ⊆ e := fun e he hsub ↦ by
              have hdiff : (e \ {u, v}).Nonempty := by
                by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
                have hc := hu3₂.ncard_eq he
                have hle : e.ncard ≤ 2 := (Set.ncard_le_ncard (Set.sdiff_eq_empty.mp hemp)
                  (Set.toFinite _)).trans (ncard_pair_le_two u v)
                omega
              obtain ⟨w, hw_mem⟩ := hdiff
              have hset : ({u, v, w} : Set V) = e := by
                ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
                refine ⟨?_, fun hze ↦ ?_⟩
                · rintro (rfl | rfl | rfl)
                  · exact hsub (by simp)
                  · exact hsub (by simp)
                  · exact hw_mem.1
                · by_cases hzu : z = u; · exact Or.inl hzu
                  by_cases hzv : z = v; · exact Or.inr (Or.inl hzv)
                  have hw_eq : e \ {u, v} = {w} := by
                    refine Set.eq_singleton_iff_unique_mem.mpr ⟨hw_mem, fun z' hz' ↦ ?_⟩
                    have h3 := hu3₂.ncard_eq he
                    have hsub_u : insert z' {u, v} ⊆ e := Set.insert_subset hz'.1 hsub
                    have hcard3 : (insert z' ({u, v} : Set V)).ncard = 3 := by
                      rw [Set.ncard_insert_of_notMem hz'.2, Set.ncard_pair huv]
                    have heq3 : insert z' ({u, v} : Set V) = e :=
                      Set.eq_of_subset_of_ncard_le hsub_u (by omega) (hu3₂.finite_of_mem he)
                    rcases (heq3 ▸ hw_mem.1 : w ∈ insert z' ({u, v} : Set V)) with rfl | hw2
                    · rfl
                    · exact (hw_mem.2 hw2).elim
                  have hz_in : z ∈ e \ {u, v} := ⟨hze, fun hz2 ↦ by
                    rcases hz2 with rfl | rfl <;> contradiction⟩
                  rw [hw_eq] at hz_in; exact Or.inr (Or.inr hz_in)
              have hex : u ≠ v ∧ ∃ w : V, ({u, v, w} : Set V) ∈ E(H) := ⟨huv, w, hset ▸ he.2⟩
              change hgcMul H x.1 y.1 = .zero at hmul0
              rw [hxu, hyv, hgcMul_vert_vert] at hmul0; split_ifs at hmul0
            obtain ⟨r, hr, hruv⟩ := exists_rainbow_three_coloring_eq
              hEfin₂.toFinset.card H₂ hu3₂ hAcyc₂ hEfin₂ rfl hnoE
            refine ⟨⟨r, hr⟩, ?_⟩
            rw [hxu, hyv, Pi.mul_apply]; dsimp only [raw]
            rw [AddIdempSemiring.ScABC.ofFinset_mul_ofFinset_of_not_disjoint]; simp [hruv]
        · have hw'u : w' ≠ u := by
            rintro rfl; change hgcMul H x.1 y.1 = .zero at hmul0
            rw [hxu, hyw, hgcMul_vert_comp] at hmul0; split_ifs at hmul0 with h; exact (h rfl).elim
          obtain ⟨r, hr, hrne⟩ := exists_rainbow_three_coloring_ne
            hEfin₂.toFinset.card H₂ hu3₂ hAcyc₂ hEfin₂ rfl hw'u
          refine ⟨⟨r, hr⟩, ?_⟩
          rw [hxu, hyw, Pi.mul_apply]; dsimp only [raw]
          rw [AddIdempSemiring.ScABC.ofFinset_mul_ofFinset_of_not_disjoint]; simp [hrne.symm]
      · rcases y.2 with hy0 | hyω | ⟨v, _, hyv⟩ | ⟨w', hyw, _⟩
        · exact ⟨Classical.arbitrary I, by
            rw [hy0, Pi.mul_apply]; dsimp only [raw]; exact mul_zero _⟩
        · exact ⟨Classical.arbitrary I, by rw [hyω, Pi.mul_apply]; exact hraw_mul_omega x.1 _⟩
        · have hwv : w ≠ v := by
            rintro rfl
            change hgcMul H x.1 y.1 = .zero at hmul0
            rw [hxw, hyv, hgcMul_comp_vert] at hmul0
            split_ifs at hmul0 with h
            exact (h rfl).elim
          obtain ⟨r, hr, hrne⟩ := exists_rainbow_three_coloring_ne
            hEfin₂.toFinset.card H₂ hu3₂ hAcyc₂ hEfin₂ rfl hwv
          refine ⟨⟨r, hr⟩, ?_⟩
          rw [hxw, hyv, Pi.mul_apply]
          dsimp only [raw]
          rw [AddIdempSemiring.ScABC.ofFinset_mul_ofFinset_of_not_disjoint]
          simp [hrne.symm]
        · refine ⟨Classical.arbitrary I, ?_⟩
          dsimp only [raw]
          rw [hxw, hyw, Pi.mul_apply, AddIdempSemiring.ScABC.ofFinset_mul_ofFinset_of_not_disjoint]
          intro hdisj
          have hle : ((Finset.univ \ ({(Classical.arbitrary I).1 w} : Finset (Fin 3))) ∪
              (Finset.univ \ ({(Classical.arbitrary I).1 w'} : Finset (Fin 3)))).card ≤ 3 :=
            (Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin 3))
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff, Finset.card_sdiff] at hle
          simp at hle
    · left
      ext r
      rcases x.2 with hx0 | hxω | ⟨u, huU, hxu⟩ | ⟨w, hxw, _⟩
      · exfalso; apply hmul0; change hgcMul H x.1 y.1 = .zero; rw [hx0, hgcMul_zero_left]
      · exfalso; apply hmul0; change hgcMul H x.1 y.1 = .zero; rw [hxω, hgcMul_omega_left]
      · rcases y.2 with hy0 | hyω | ⟨v, hvU, hyv⟩ | ⟨w', hyw, _⟩
        · exfalso; apply hmul0; change hgcMul H x.1 y.1 = .zero; rw [hy0, hgcMul_zero_right]
        · exfalso; apply hmul0; change hgcMul H x.1 y.1 = .zero; rw [hyω, hgcMul_omega_right]
        · have hmul_eq : hgcMul H x.1 y.1 = (x * y).1 := rfl
          rw [hxu, hyv, hgcMul_vert_vert] at hmul_eq
          split_ifs at hmul_eq with hex
          · set w := hex.2.choose
            have heH : ({u, v, w} : Set V) ∈ E(H) := hex.2.choose_spec
            have heH₂ : ({u, v, w} : Set V) ∈ E(H₂) := by
              rw [Hypergraph.edgeInduce_edgeSet]
              refine ⟨⟨heH, ?_⟩, heH⟩
              have hsub : ({u, v} : Set V) ⊆ ({u, v, w} : Set V) ∩ (U : Set V) := by
                intro z hz; rcases hz with rfl | rfl
                · exact ⟨by simp, Finset.mem_coe.mpr huU⟩
                · exact ⟨by simp, Finset.mem_coe.mpr hvU⟩
              calc 2 = ({u, v} : Set V).ncard := (Set.ncard_pair hex.1).symm
                _ ≤ (({u, v, w} : Set V) ∩ (U : Set V)).ncard :=
                  Set.ncard_le_ncard hsub (Set.toFinite _)
            obtain ⟨a₁, ha₁, b₁, hb₁, d₁, hd₁, hr₀, hr₁, hr₂⟩ := r.2 ({u, v, w} : Set V) heH₂
            have h_inj : Set.InjOn r.1 ({u, v, w} : Set V) := by
              have hfin := Set.toFinite ({u, v, w} : Set V)
              have huniv : hfin.toFinset.image r.1 = Finset.univ := by
                ext q; simp only [Finset.mem_image, Finset.mem_univ, iff_true]
                fin_cases q
                · exact ⟨a₁, hfin.mem_toFinset.mpr ha₁, hr₀⟩
                · exact ⟨b₁, hfin.mem_toFinset.mpr hb₁, hr₁⟩
                · exact ⟨d₁, hfin.mem_toFinset.mpr hd₁, hr₂⟩
              have hcard3 : hfin.toFinset.card = 3 :=
                (Set.ncard_eq_toFinset_card _ hfin).symm.trans (hu3.ncard_eq heH)
              have hinj_fin := Finset.card_image_iff.mp
                (by rw [huniv, Finset.card_univ, Fintype.card_fin, hcard3])
              intro z₁ hz₁ z₂ hz₂ hzz
              exact hinj_fin (hfin.mem_toFinset.mpr hz₁) (hfin.mem_toFinset.mpr hz₂) hzz
            have hdisj : Disjoint ({r.1 u} : Finset (Fin 3)) {r.1 v} := by
              rw [Finset.disjoint_singleton]
              exact fun hruv ↦ hex.1 (h_inj (by simp) (by simp) hruv)
            rw [← hmul_eq, hxu, hyv, Pi.mul_apply]
            dsimp only [raw]
            rw [AddIdempSemiring.ScABC.ofFinset_mul_ofFinset_of_disjoint _ _ hdisj,
              AddIdempSemiring.ScABC.ofFinset_inj]
            have huw : u ≠ w := fun huw_eq ↦ by
              have hc := hu3.ncard_eq heH
              have hset : ({u, v, u} : Set V) = {u, v} := by ext; simp [or_comm]
              rw [← huw_eq, hset] at hc
              have hle := ncard_pair_le_two u v
              omega
            have hvw : v ≠ w := fun hvw_eq ↦ by
              have hc := hu3.ncard_eq heH
              have hset : ({u, v, v} : Set V) = {u, v} := by ext; simp
              rw [← hvw_eq, hset] at hc
              have hle := ncard_pair_le_two u v
              omega
            ext q
            simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and,
              Finset.mem_union]
            constructor
            · intro hqw
              exact fin3_eq_or_eq_of_ne q (r.1 u) (r.1 v) (r.1 w)
                (fun h ↦ hex.1 (h_inj (by simp) (by simp) h))
                (fun h ↦ huw (h_inj (by simp) (by simp) h))
                (fun h ↦ hvw (h_inj (by simp) (by simp) h))
                hqw
            · rintro (rfl | rfl)
              · exact fun h ↦ huw (h_inj (by simp) (by simp) h)
              · exact fun h ↦ hvw (h_inj (by simp) (by simp) h)
          · exfalso; exact hmul0 hmul_eq.symm
        · have hmul_eq : hgcMul H x.1 y.1 = (x * y).1 := rfl
          rw [hxu, hyw, hgcMul_vert_comp] at hmul_eq
          split_ifs at hmul_eq with hw'u
          · subst hw'u
            rw [← hmul_eq, hxu, hyw, Pi.mul_apply]
            dsimp only [raw]
            rw [AddIdempSemiring.ScABC.ofFinset_mul_ofFinset_of_disjoint _ _ (by simp),
              AddIdempSemiring.ScABC.abc_eq_ofFinset_univ, AddIdempSemiring.ScABC.ofFinset_inj]
            ext q; simp; tauto
          · exfalso; exact hmul0 hmul_eq.symm
      · rcases y.2 with hy0 | hyω | ⟨v, _, hyv⟩ | ⟨w', hyw, _⟩
        · exfalso; apply hmul0; change hgcMul H x.1 y.1 = .zero; rw [hy0, hgcMul_zero_right]
        · exfalso; apply hmul0; change hgcMul H x.1 y.1 = .zero; rw [hyω, hgcMul_omega_right]
        · have hmul_eq : hgcMul H x.1 y.1 = (x * y).1 := rfl
          rw [hxw, hyv, hgcMul_comp_vert] at hmul_eq
          split_ifs at hmul_eq with hwv
          · subst hwv
            rw [← hmul_eq, hxw, hyv, Pi.mul_apply]
            dsimp only [raw]
            rw [AddIdempSemiring.ScABC.ofFinset_mul_ofFinset_of_disjoint _ _ (by simp),
              AddIdempSemiring.ScABC.abc_eq_ofFinset_univ, AddIdempSemiring.ScABC.ofFinset_inj]
            ext q; simp; tauto
          · exfalso; exact hmul0 hmul_eq.symm
        · exfalso; apply hmul0; change hgcMul H x.1 y.1 = .zero; rw [hxw, hyw]; rfl
  let fam : I → Bundled.{0} addIdempSemiring.Structure :=
    fun _ ↦ AddIdempSemiring.bundled AddIdempSemiring.ScABC
  let strK : addIdempSemiring.Structure K := @AddIdempSemiring.toStructure K _
  let strQ : addIdempSemiring.Structure (AddIdempSemiring.IdealQuotient hJK) :=
    @AddIdempSemiring.toStructure (AddIdempSemiring.IdealQuotient hJK)
      (AddIdempSemiring.instAddIdempSemiringIdealQuotient hJK)
  have hK_mem : Bundled.of (c := addIdempSemiring.Structure) (∀ i : I, fam i) ∈ 𝒱 :=
    hcl.2.2 (pi_mem_classP fun _ ↦ hScABC)
  have hK_str : (⟨K, strK⟩ : Bundled.{0} addIdempSemiring.Structure) =
      Bundled.of (c := addIdempSemiring.Structure) (∀ i : I, fam i) :=
    congrArg (fun str ↦ (⟨K, str⟩ : Bundled.{0} addIdempSemiring.Structure))
      (AddIdempSemiring.toStructure_pi_eq_piStructure fun _ : I ↦ AddIdempSemiring.ScABC)
  have hQ_str : (⟨AddIdempSemiring.IdealQuotient hJK,
      @FirstOrder.Language.Congruence.instStructureQuotient _ _ strK
        (AddIdempSemiring.idealCongruence hJK)⟩ :
      Bundled.{0} addIdempSemiring.Structure) =
      ⟨AddIdempSemiring.IdealQuotient hJK, strQ⟩ :=
    congrArg (fun str ↦ (⟨AddIdempSemiring.IdealQuotient hJK, str⟩ :
      Bundled.{0} addIdempSemiring.Structure))
      (AddIdempSemiring.toStructure_idealQuotient_eq hJK).symm
  have hQ_mem : (⟨AddIdempSemiring.IdealQuotient hJK, strQ⟩ :
      Bundled.{0} addIdempSemiring.Structure) ∈ 𝒱 :=
    hQ_str ▸ hcl.1 ⟨⟨K, strK⟩, hK_str ▸ hK_mem,
      @FirstOrder.Language.Congruence.quotMk _ _ strK (AddIdempSemiring.idealCongruence hJK),
      @FirstOrder.Language.Congruence.quotMk_surjective _ _ strK
        (AddIdempSemiring.idealCongruence hJK)⟩
  refine hcl.2.1 ⟨⟨AddIdempSemiring.IdealQuotient hJK, strQ⟩, hQ_mem,
    ⟨⟨⟨φ, hφ_inj⟩, ?_, fun r _ ↦ Empty.elim r⟩⟩⟩
  intro _ f xs
  cases f with
  | add =>
    exact (hφ_add (xs 0) (xs 1)).trans
      ((@FirstOrder.Language.Congruence.funMap_quotMk _ _ strK
        (AddIdempSemiring.idealCongruence hJK) _ addIdempAddFunc (fun i ↦ raw (xs i).1)).symm)
  | mul =>
    exact (hφ_mul (xs 0) (xs 1)).trans
      ((@FirstOrder.Language.Congruence.funMap_quotMk _ _ strK
        (AddIdempSemiring.idealCongruence hJK) _ addIdempMulFunc (fun i ↦ raw (xs i).1)).symm)

end SubalgebraQuotientEmbedding

/-! ### Main Theorem: Lemma 3.1 -/

/-- **Gao–Jackson–Ren Hypergraph Nonfinite-Basis Criterion (`\label{lem26052501}`, Lemma 3.1)**:
for any fixed sequence `(H n)` (`n ≥ 2`) of finite `3`-uniform non-`2`-colorable hypergraphs with
Berge girth `> 3 \binom{3n}{2}`, nonempty edge set, and no isolated vertices, if an equational
variety `𝒱` of additively idempotent semirings contains `S_c(abc)` and for every `n ≥ 2` there
exists `v_n ∈ V(H n)` such that `𝒱` satisfies `\mathbf{t}_{H n} ≈ \mathbf{t}_{H n} + x_{v_n}`,
then `𝒱` is nonfinitely based. -/
theorem gaoJacksonRen_hypergraph_criterion
    (V : ℕ → Type) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (H : ∀ n, Hypergraph (V n))
    (hu3 : ∀ n, 2 ≤ n → (H n).IsUniform 3)
    (hE : ∀ n, 2 ≤ n → E(H n).Nonempty)
    (_hnot2 : ∀ n, 2 ≤ n → ¬ (H n).IsTwoColorable)
    (hgirth : ∀ n, 2 ≤ n → ((3 * (3 * n).choose 2 : ℕ) : ℕ∞) < (H n).egirth)
    (hnoiso : ∀ n, 2 ≤ n → ∀ v : V n, ∃ e ∈ E(H n), v ∈ e)
    (𝒱 : Set (Bundled.{0} addIdempSemiring.Structure))
    (hVar : FirstOrder.Language.IsEquationalVariety 𝒱)
    (hScABC : AddIdempSemiring.bundled AddIdempSemiring.ScABC ∈ 𝒱)
    (hId : ∀ (n : ℕ) (hn : 2 ≤ n), ∃ v₀ : V n, ∀ A ∈ 𝒱,
      SatisfiesEquation A (hypergraphTerm (H n) (hu3 n hn) (hE n hn))
        (AddIdempSemiring.addTerm (hypergraphTerm (H n) (hu3 n hn) (hE n hn)) (Term.var v₀))) :
    ¬ FirstOrder.Language.IsFinitelyBasedClass 𝒱 := by
  classical
  refine not_isFinitelyBasedClass_of_forall_generated_mem_of_le 2 fun n hn ↦ ?_
  have hu3n : (H n).IsUniform 3 := hu3 n hn
  have hEn : E(H n).Nonempty := hE n hn
  have hgirthn : ((3 * (3 * n).choose 2 : ℕ) : ℕ∞) < (H n).egirth := hgirth n hn
  have h3_le : ((3 : ℕ) : ℕ∞) ≤ (H n).egirth := by
    refine le_trans ?_ (le_of_lt hgirthn)
    have hch : 15 ≤ (3 * n).choose 2 :=
      le_trans (by decide : 15 ≤ (6 : ℕ).choose 2) (Nat.choose_le_choose 2 (by omega))
    exact_mod_cast (show 3 ≤ 3 * (3 * n).choose 2 by omega)
  have hlin : (H n).IsLinear := (H n).three_le_egirth_iff_isLinear.mp h3_le
  have hnoison : ∀ v : V n, ∃ e ∈ E(H n), v ∈ e := hnoiso n hn
  let instAI : AddIdempSemiring (HGCritElem (V n)) :=
    instAddIdempSemiringHGCrit (H n) hu3n hlin
  let A : Bundled.{0} addIdempSemiring.Structure :=
    @AddIdempSemiring.bundled (HGCritElem (V n)) instAI
  refine ⟨A, fun hAV ↦ ?_, fun S ⟨G, hGcard, hGtop⟩ ↦ ?_⟩
  · obtain ⟨v₀, hEq⟩ := hId n hn
    have hsat : @Term.realize _ (HGCritElem (V n))
        (@AddIdempSemiring.toStructure _ instAI) _ (HGCritElem.vert)
        (hypergraphTerm (H n) hu3n hEn) =
        @Term.realize _ (HGCritElem (V n))
        (@AddIdempSemiring.toStructure _ instAI) _ (HGCritElem.vert)
        (AddIdempSemiring.addTerm (hypergraphTerm (H n) hu3n hEn) (Term.var v₀)) :=
      satisfiesEquation_iff.mp (hEq A hAV) (HGCritElem.vert)
    have homega := realize_hypergraphTerm_eq_omega (H n) hu3n hlin hEn
    have hadd := @AddIdempSemiring.realize_addTerm
      (V n) (HGCritElem (V n))
      instAI.toAdd instAI.toMul _ (@AddIdempSemiring.instCompatibleToStructure _ instAI)
      (hypergraphTerm (H n) hu3n hEn) (Term.var v₀) (HGCritElem.vert)
    rw [hadd, Term.realize_var, homega] at hsat
    change (HGCritElem.omega : HGCritElem _) =
      (if (HGCritElem.omega : HGCritElem _) = .vert v₀ then .omega else .zero) at hsat
    split_ifs at hsat <;> contradiction
  · let U : Finset (V n) := G.biUnion fun g ↦ hgcVertsOf (H n) g.1
    have hU : U.card ≤ 3 * n := by
      calc U.card ≤ ∑ g ∈ G, (hgcVertsOf (H n) g.1).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ G, 2 := Finset.sum_le_sum fun g _ ↦ card_hgcVertsOf_le_two (H n) g.1
        _ = G.card * 2 := by simp
        _ ≤ n * 2 := Nat.mul_le_mul_right 2 hGcard
        _ ≤ 3 * n := by omega
    let B : addIdempSemiring.Substructure ↑A := hgcSubalgebraOfFinset (H n) hu3n hlin U
    have hG_sub : S.subtype.toHom '' (G : Set S) ⊆ (B : Set ↑A) := by
      rintro _ ⟨g, hg, rfl⟩
      rcases g with ⟨gv, _⟩
      cases gv with
      | zero => exact Or.inl rfl
      | omega => exact Or.inr (Or.inl rfl)
      | vert v =>
        refine Or.inr (Or.inr (Or.inl ⟨v, ?_, rfl⟩))
        exact Finset.mem_biUnion.mpr ⟨⟨.vert v, ‹_›⟩, Finset.mem_coe.mp hg, by simp [hgcVertsOf]⟩
      | comp w =>
        refine Or.inr (Or.inr (Or.inr ⟨w, rfl, ?_⟩))
        have hex : ∃ u v : V n, ({u, v, w} : Set _) ∈ E(H n) := by
          obtain ⟨e, he, hwe⟩ := hnoison w
          have hfin : e.Finite := Set.toFinite e
          have hcard3 : hfin.toFinset.card = 3 :=
            (Set.ncard_eq_toFinset_card e hfin).symm.trans (hu3n.ncard_eq he)
          have hwer : (hfin.toFinset.erase w).card = 2 := by
            rw [Finset.card_erase_of_mem (hfin.mem_toFinset.mpr hwe), hcard3]
          obtain ⟨u, v, huv, her⟩ := Finset.card_eq_two.mp hwer
          refine ⟨u, v, ?_⟩
          have hset : ({u, v, w} : Set _) = e := by
            have hfin_eq : insert w ({u, v} : Finset _) = hfin.toFinset := by
              rw [← her, Finset.insert_erase (hfin.mem_toFinset.mpr hwe)]
            have hcoe : ((insert w ({u, v} : Finset (V n)) :
                Finset (V n)) : Set (V n)) = (hfin.toFinset : Set (V n)) :=
              congrArg (fun s : Finset (V n) ↦ (s : Set (V n))) hfin_eq
            rw [Set.Finite.coe_toFinset] at hcoe
            ext z
            have hz := Set.ext_iff.mp hcoe z
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hz ⊢
            tauto
          exact hset.symm ▸ he
        refine ⟨hex.choose, ?_, hex.choose_spec.choose, ?_, hex.choose_spec.choose_spec⟩
        · refine Finset.mem_biUnion.mpr ⟨⟨.comp w, ‹_›⟩, Finset.mem_coe.mp hg, ?_⟩
          dsimp only [hgcVertsOf]
          split_ifs
          simp
        · refine Finset.mem_biUnion.mpr ⟨⟨.comp w, ‹_›⟩, Finset.mem_coe.mp hg, ?_⟩
          dsimp only [hgcVertsOf]
          split_ifs
          simp
    have hSB : Substructure.map S.subtype.toHom ⊤ ≤ B := by
      rw [← hGtop, Substructure.map_closure]
      exact Substructure.closure_le.mpr hG_sub
    have hcl := isEquationalVariety_iff_closed.mp hVar
    exact hcl.2.1 ⟨Bundled.of (c := addIdempSemiring.Structure) B,
      hgcSubalgebraOfFinset_mem_variety hVar hScABC hu3n hlin (Set.toFinite E(H n)) hn hgirthn hU,
      ⟨⟨⟨fun x ↦ ⟨x.1, hSB ⟨x, trivial, rfl⟩⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : B → ↑A) h)⟩,
        fun {_} f xs ↦ by cases f <;> rfl, fun r _ ↦ Empty.elim r⟩⟩⟩

end Papers.arxiv_2607_09677
