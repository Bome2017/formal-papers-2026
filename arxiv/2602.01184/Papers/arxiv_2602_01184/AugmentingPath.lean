/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Jankó, Attila Joó, "Well-order
   a flame", arXiv:2602.01184v1, https://arxiv.org/abs/2602.01184. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01184.BalancedDecomposition

/-!
# Augmenting Path Dichotomy for Infinite Directed Multigraphs

Establishes the exclusive augmenting path dichotomy (`augmenting_path_dichotomy`,
`augmenting_path_dichotomy_or`) between finite path-system augmentation (`OptionI`) and
in-cut transversal obstruction (`OptionII`) for arbitrary (possibly infinite or uncountable)
`r`-rooted directed multigraphs, together with single-missing-edge cover completion
(`isCoverable_of_optionI_sdiff_singleton`). Looplessness is not required because simple
directed paths and in-cuts already ignore self-loops.

## Main declarations

- **Augmentation and transversal options**: `OptionI`, `optionI_def`, `optionI_iff`,
  `OptionII`, `optionII_def`, `optionII_iff`.
- **Exclusive dichotomy and single-edge completion**: `not_optionI_and_optionII`,
  `optionI_or_optionII`, `augmenting_path_dichotomy`, `augmenting_path_dichotomy_or`,
  `isCoverable_of_optionI_sdiff_singleton`.

## Source correspondence

`Well-order_a_flame.tex` (`arXiv:2602.01184v1`, Section 3,
lines 371–404):
- Lemma `\label{lem: Augmenting path lemma}` (lines 371–404): `OptionI`, `OptionII`,
  `not_optionI_and_optionII`, `optionI_or_optionII`, `augmenting_path_dichotomy`,
  `augmenting_path_dichotomy_or`, `isCoverable_of_optionI_sdiff_singleton`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_01184

open DirectedMultigraph TauCeti TauCeti.ArrowWalk

/-! ### 1. Finite-Augmentation and In-Cut Transversal Conditions -/

section Options

variable {V E : Type*}

/-- Finite-augmentation condition for a system `Ps` of directed walks from `r` to `v` in `G`:
there exists a system `Qs` of pairwise edge-disjoint simple `r`–`v` paths with `Ps \ Qs` and
`Qs \ Ps` both finite, `(Qs \ Ps).ncard = (Ps \ Qs).ncard + 1`, and `Qs` covering every
`r`-outgoing and every `v`-ingoing edge covered by `Ps`. -/
def OptionI (G : DirectedMultigraph V E) (r v : V)
    (Ps : Set (ArrowWalk G.ArrowHom r v)) : Prop :=
  ∃ Qs : Set (ArrowWalk G.ArrowHom r v),
    (∀ q ∈ Qs, q.IsPath) ∧
    Qs.Pairwise (fun q₁ q₂ ↦ Disjoint (edgeSet q₁) (edgeSet q₂)) ∧
    (Ps \ Qs).Finite ∧ (Qs \ Ps).Finite ∧ (Qs \ Ps).ncard = (Ps \ Qs).ncard + 1 ∧
    (∀ e, G.src e = r → e ∈ (⋃ p ∈ Ps, edgeSet p) → e ∈ (⋃ q ∈ Qs, edgeSet q)) ∧
    (∀ e, G.tgt e = v → e ∈ (⋃ p ∈ Ps, edgeSet p) → e ∈ (⋃ q ∈ Qs, edgeSet q))

/-- Definitional equality for `OptionI`. -/
theorem optionI_def (G : DirectedMultigraph V E) (r v : V)
    (Ps : Set (ArrowWalk G.ArrowHom r v)) :
    OptionI G r v Ps =
      (∃ Qs : Set (ArrowWalk G.ArrowHom r v),
        (∀ q ∈ Qs, q.IsPath) ∧
        Qs.Pairwise (fun q₁ q₂ ↦ Disjoint (edgeSet q₁) (edgeSet q₂)) ∧
        (Ps \ Qs).Finite ∧ (Qs \ Ps).Finite ∧ (Qs \ Ps).ncard = (Ps \ Qs).ncard + 1 ∧
        (∀ e, G.src e = r → e ∈ (⋃ p ∈ Ps, edgeSet p) → e ∈ (⋃ q ∈ Qs, edgeSet q)) ∧
        (∀ e, G.tgt e = v → e ∈ (⋃ p ∈ Ps, edgeSet p) → e ∈ (⋃ q ∈ Qs, edgeSet q))) := rfl

/-- Logical characterization of `OptionI`. -/
theorem optionI_iff {G : DirectedMultigraph V E} {r v : V}
    {Ps : Set (ArrowWalk G.ArrowHom r v)} :
    OptionI G r v Ps ↔
      ∃ Qs : Set (ArrowWalk G.ArrowHom r v),
        (∀ q ∈ Qs, q.IsPath) ∧
        Qs.Pairwise (fun q₁ q₂ ↦ Disjoint (edgeSet q₁) (edgeSet q₂)) ∧
        (Ps \ Qs).Finite ∧ (Qs \ Ps).Finite ∧ (Qs \ Ps).ncard = (Ps \ Qs).ncard + 1 ∧
        (∀ e, G.src e = r → e ∈ (⋃ p ∈ Ps, edgeSet p) → e ∈ (⋃ q ∈ Qs, edgeSet q)) ∧
        (∀ e, G.tgt e = v → e ∈ (⋃ p ∈ Ps, edgeSet p) → e ∈ (⋃ q ∈ Qs, edgeSet q)) := Iff.rfl

/-- In-cut transversal obstruction for a system `Ps` of directed walks from `r` to `v` in `G`:
there exists a vertex set `X` containing `v` and avoiding `r` such that `inCut G Set.univ X` is a
transversal of `Ps`. -/
def OptionII (G : DirectedMultigraph V E) (r v : V)
    (Ps : Set (ArrowWalk G.ArrowHom r v)) : Prop :=
  ∃ X : Set V, v ∈ X ∧ r ∉ X ∧ IsTransversal G Ps (inCut G Set.univ X)

/-- Definitional equality for `OptionII`. -/
theorem optionII_def (G : DirectedMultigraph V E) (r v : V)
    (Ps : Set (ArrowWalk G.ArrowHom r v)) :
    OptionII G r v Ps =
      (∃ X : Set V, v ∈ X ∧ r ∉ X ∧ IsTransversal G Ps (inCut G Set.univ X)) := rfl

/-- Logical characterization of `OptionII`. -/
theorem optionII_iff {G : DirectedMultigraph V E} {r v : V}
    {Ps : Set (ArrowWalk G.ArrowHom r v)} :
    OptionII G r v Ps ↔
      ∃ X : Set V, v ∈ X ∧ r ∉ X ∧ IsTransversal G Ps (inCut G Set.univ X) := Iff.rfl

end Options

/-! ### 2. Mutual Exclusivity of Finite Augmentation and In-Cut Transversals -/

section DichotomyExclusive

variable {V E : Type*}

/-- Finite augmentation `OptionI G r v Ps` and an in-cut transversal obstruction `OptionII G r v Ps`
are mutually exclusive for every walk system `Ps` from `r` to `v`. -/
theorem not_optionI_and_optionII (G : DirectedMultigraph V E) {r v : V}
    {Ps : Set (ArrowWalk G.ArrowHom r v)} :
    ¬ (OptionI G r v Ps ∧ OptionII G r v Ps) := by
  classical
  rintro ⟨⟨Qs, _, hQdisj, hfinPQ, hfinQP, hcard, -, -⟩, ⟨X, hvX, hrX, htrans⟩⟩
  obtain ⟨q₀, -⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (Qs \ Ps).ncard ≠ 0)
  let S : Set E := inCut G Set.univ X
  let Unused : Set E := {e ∈ S | ∀ p ∈ Ps ∩ Qs, e ∉ edgeSet p}
  have hex_P : ∀ e : E, e ∈ Unused → ∃ p ∈ Ps, e ∈ edgeSet p := fun e he ↦
    let ⟨p, hp, hpe⟩ := Set.mem_iUnion₂.mp (htrans.1 he.1); ⟨p, hp, hpe⟩
  let φ : E → ArrowWalk G.ArrowHom r v :=
    fun e ↦ if he : e ∈ Unused then (hex_P e he).choose else q₀
  have hφ_mem : ∀ e ∈ Unused, φ e ∈ Ps \ Qs := by
    intro e he
    simp only [φ, dite_eq_left_of_eq_true (eq_true he)]
    have hspec := (hex_P e he).choose_spec
    exact ⟨hspec.1, fun hQ ↦ he.2 _ ⟨hspec.1, hQ⟩ hspec.2⟩
  have hφ_inj : Set.InjOn φ Unused := by
    intro e₁ he₁ e₂ he₂ heq
    simp only [φ, dite_eq_left_of_eq_true (eq_true he₁),
      dite_eq_left_of_eq_true (eq_true he₂)] at heq
    have hspec₁ := (hex_P e₁ he₁).choose_spec
    have hspec₂ := (hex_P e₂ he₂).choose_spec
    obtain ⟨_, _, huniq⟩ := htrans.2 _ hspec₁.1
    exact (huniq e₁ ⟨hspec₁.2, he₁.1⟩).trans (huniq e₂ ⟨heq ▸ hspec₂.2, he₂.1⟩).symm
  have hUnused_le : Unused.ncard ≤ (Ps \ Qs).ncard :=
    Set.ncard_le_ncard_of_injOn φ hφ_mem hφ_inj hfinPQ
  have hUnused_fin : Unused.Finite :=
    hfinPQ.finite_of_encard_le (Set.encard_le_encard_of_injOn hφ_mem hφ_inj)
  have hex_Q : ∀ q : ArrowWalk G.ArrowHom r v,
      ∃ e : E, e ∈ edgeSet q ∧ e ∈ S := fun q ↦ by
    obtain ⟨e, hqe, heS, -⟩ := exists_last_inCut_edge q hrX hvX; exact ⟨e, hqe, heS⟩
  let ψ : ArrowWalk G.ArrowHom r v → E := fun q ↦ (hex_Q q).choose
  have hψ_mem : ∀ q ∈ Qs \ Ps, ψ q ∈ Unused := fun q hq ↦
    ⟨(hex_Q q).choose_spec.2, fun p hp hep ↦
      Set.disjoint_left.mp (hQdisj hq.1 hp.2 (fun hqp ↦ hq.2 (hqp ▸ hp.1)))
        (hex_Q q).choose_spec.1 hep⟩
  have hψ_inj : Set.InjOn ψ (Qs \ Ps) := fun q₁ hq₁ q₂ hq₂ heq ↦ by_contra fun hne ↦ by
    change (hex_Q q₁).choose = (hex_Q q₂).choose at heq
    exact Set.disjoint_left.mp (hQdisj hq₁.1 hq₂.1 hne)
      (hex_Q q₁).choose_spec.1 (heq ▸ (hex_Q q₂).choose_spec.1)
  have hQP_le : (Qs \ Ps).ncard ≤ Unused.ncard :=
    Set.ncard_le_ncard_of_injOn ψ hψ_mem hψ_inj hUnused_fin
  omega

end DichotomyExclusive

/-! ### 3. Auxiliary Residual Digraph and the Augmenting Path Dichotomy -/

section ResidualAndDichotomy

variable {V E : Type*}

/-- Auxiliary residual digraph of `G` with respect to an edge set `F`: edges in `F` are reversed
and edges outside `F` retain their original orientation. -/
private noncomputable def resGraph (G : DirectedMultigraph V E) (F : Set E) :
    DirectedMultigraph V E where
  src e := by classical exact if e ∈ F then G.tgt e else G.src e
  tgt e := by classical exact if e ∈ F then G.src e else G.tgt e

@[simp] private lemma resGraph_src (G : DirectedMultigraph V E) (F : Set E) (e : E) :
    (resGraph G F).src e = by classical exact if e ∈ F then G.tgt e else G.src e := rfl

@[simp] private lemma resGraph_tgt (G : DirectedMultigraph V E) (F : Set E) (e : E) :
    (resGraph G F).tgt e = by classical exact if e ∈ F then G.src e else G.tgt e := rfl

private lemma backward_reaches_of_edgeSet_subset {G : DirectedMultigraph V E} {F : Set E}
    {r s t : V} (q : ArrowWalk G.ArrowHom s t) (hq : edgeSet q ⊆ F)
    (ht : Nonempty (ArrowWalk (resGraph G F).ArrowHom r t)) :
    Nonempty (ArrowWalk (resGraph G F).ArrowHom r s) := by
  classical
  induction q with
  | nil => exact ht
  | @cons u c q' a ih =>
    change ArrowWalk G.ArrowHom s u at q'; change G.ArrowHom u c at a
    have haF : a.1 ∈ F := hq (by simp)
    obtain ⟨wt⟩ := ht
    exact ih (fun e he ↦ hq (by simp [he]))
      ⟨wt.cons ⟨a.1, by simp [haF, a.2.2], by simp [haF, a.2.1]⟩⟩

private lemma optionII_of_not_reachable_resGraph {G : DirectedMultigraph V E} {r v : V}
    {Ps : Set (ArrowWalk G.ArrowHom r v)}
    (hvR : IsEmpty (ArrowWalk (resGraph G (⋃ p ∈ Ps, edgeSet p)).ArrowHom r v)) :
    OptionII G r v Ps := by
  classical
  let UEdges : Set E := ⋃ p ∈ Ps, edgeSet p
  let D' := resGraph G UEdges
  let R : Set V := {w : V | Nonempty (ArrowWalk D'.ArrowHom r w)}
  let X : Set V := Rᶜ
  have hvX : v ∈ X := fun ⟨w⟩ ↦ hvR.false w
  have hrX : r ∉ X := fun h ↦ h ⟨nil r⟩
  refine ⟨X, hvX, hrX, fun e hecut ↦ ?_, fun p hp ↦ ?_⟩
  · by_contra heU
    obtain ⟨w⟩ : Nonempty (ArrowWalk D'.ArrowHom r (G.src e)) := not_not.mp hecut.2.1
    exact hecut.2.2 ⟨w.cons ⟨e, by simp only [D', UEdges, resGraph_src, heU, ↓reduceIte],
      by simp only [D', UEdges, resGraph_tgt, heU, ↓reduceIte]⟩⟩
  · obtain ⟨e₀, he₀, he₀cut, -⟩ := exists_last_inCut_edge p hrX hvX
    refine ⟨e₀, ⟨he₀, he₀cut⟩, fun e ⟨he, hecut⟩ ↦ ?_⟩
    obtain ⟨p₁, p₂, hpeq⟩ := exists_eq_comp_cons_comp_of_mem_edgeSet he₀
    have hp_sub : edgeSet p ⊆ UEdges := Set.subset_iUnion₂ (s := fun p _ ↦ edgeSet p) p hp
    have he_split : e ∈ edgeSet p₁ ∨ e = e₀ ∨ e ∈ edgeSet p₂ := by
      rw [hpeq, edgeSet_comp, edgeSet_comp, edgeSet_cons, edgeSet_nil] at he
      simpa only [Set.mem_union, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false,
        or_assoc] using he
    rcases he_split with he₁ | rfl | he₂
    · obtain ⟨_, q₂, hp₁eq⟩ := exists_eq_comp_cons_comp_of_mem_edgeSet he₁
      exact (hecut.2.2 (backward_reaches_of_edgeSet_subset q₂
        (fun a ha ↦ hp_sub <| by rw [hpeq, hp₁eq]; simp [ha]) (not_not.mp he₀cut.2.1))).elim
    · rfl
    · obtain ⟨q₁, _, hp₂eq⟩ := exists_eq_comp_cons_comp_of_mem_edgeSet he₂
      exact (he₀cut.2.2 (backward_reaches_of_edgeSet_subset q₁
        (fun a ha ↦ hp_sub <| by rw [hpeq, hp₂eq]; simp [ha]) (not_not.mp hecut.2.1))).elim

private lemma optionI_of_reachable_resGraph {G : DirectedMultigraph V E} {r v : V}
    (hr : G.IsRooted r) (hv : v ≠ r) {Ps : Set (ArrowWalk G.ArrowHom r v)}
    (hP : ∀ p ∈ Ps, p.IsPath)
    (hdisj : Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)))
    (w_res : ArrowWalk (resGraph G (⋃ p ∈ Ps, edgeSet p)).ArrowHom r v) :
    OptionI G r v Ps := by
  classical
  let UEdges : Set E := ⋃ p ∈ Ps, edgeSet p
  let D' := resGraph G UEdges
  obtain ⟨P_res, hP_res, -⟩ := w_res.exists_isPath_arrows_subset
  let Ps_hit : Set (ArrowWalk G.ArrowHom r v) :=
    {p ∈ Ps | ¬ Disjoint (edgeSet p) (edgeSet P_res)}
  have hex_hit : ∀ p : ArrowWalk G.ArrowHom r v,
      p ∈ Ps_hit → ∃ e : E, e ∈ edgeSet p ∧ e ∈ edgeSet P_res := fun p hp ↦
    Set.not_disjoint_iff.mp hp.2
  have hPs_hit_fin : Ps_hit.Finite := by
    by_cases hne : Ps_hit.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      obtain ⟨e₀, _⟩ := hex_hit p₀ hp₀
      let φ : ArrowWalk G.ArrowHom r v → E :=
        fun p ↦ if hp : p ∈ Ps_hit then (hex_hit p hp).choose else e₀
      refine Set.Finite.of_finite_image (f := φ) ((edgeSet_finite P_res).subset ?_)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      · rintro _ ⟨p, hp, rfl⟩
        simp only [φ, dite_eq_left_of_eq_true (eq_true hp)]; exact (hex_hit p hp).choose_spec.2
      · simp only [φ, dite_eq_left_of_eq_true (eq_true hp₁),
          dite_eq_left_of_eq_true (eq_true hp₂)] at heq
        by_contra hne_p
        exact Set.disjoint_left.mp (hdisj hp₁.1 hp₂.1 hne_p)
          (hex_hit p₁ hp₁).choose_spec.1 (heq ▸ (hex_hit p₂ hp₂).choose_spec.1)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty
  let Ps₀ : Finset (ArrowWalk G.ArrowHom r v) := hPs_hit_fin.toFinset
  let H₀ : Finset E := Ps₀.biUnion fun p ↦ edgeFinset p
  let P₀ : Finset E := edgeFinset P_res
  let F_sym : Finset E := (H₀ \ P₀) ∪ (P₀ \ H₀)
  let k : ℕ := Ps₀.card
  have hPs₀_disj : (Ps₀ : Set (ArrowWalk G.ArrowHom r v)).PairwiseDisjoint
      (fun p ↦ edgeFinset p) := fun p₁ hp₁ p₂ hp₂ hne ↦ by
    rw [Finset.mem_coe, hPs_hit_fin.mem_toFinset] at hp₁ hp₂
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro e he₁ he₂; rw [mem_edgeFinset] at he₁ he₂
    exact Set.disjoint_left.mp (hdisj hp₁.1 hp₂.1 hne) he₁ he₂
  have hH₀_sub : (H₀ : Set E) ⊆ UEdges := fun e he ↦ by
    rw [Finset.mem_coe, Finset.mem_biUnion] at he
    obtain ⟨p, hp, hep⟩ := he
    exact Set.mem_iUnion₂.mpr ⟨p, (hPs_hit_fin.mem_toFinset.mp hp).1, mem_edgeFinset.mp hep⟩
  have hP₀_inter : ∀ e ∈ P₀, e ∈ UEdges → e ∈ H₀ := fun e heP heU ↦ by
    obtain ⟨p, hp, hep⟩ := Set.mem_iUnion₂.mp heU
    exact Finset.mem_biUnion.mpr ⟨p, hPs_hit_fin.mem_toFinset.mpr
      ⟨hp, Set.not_disjoint_iff.mpr ⟨e, hep, mem_edgeFinset.mp heP⟩⟩,
      mem_edgeFinset.mpr hep⟩
  have hbal_F_sym : ∀ x : V, ∑ e ∈ F_sym, edgeBal G x e =
      ((k : ℤ) + 1) * ((if r = x then 1 else 0) - (if v = x then 1 else 0)) := by
    intro x
    have hdisj_sym : Disjoint (H₀ \ P₀) (P₀ \ H₀) :=
      Finset.disjoint_left.mpr fun e h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
    have hsum_F_sym := Finset.sum_union hdisj_sym (f := edgeBal G x)
    have hsum_H₀ : ∑ e ∈ H₀, edgeBal G x e =
        ∑ e ∈ H₀ \ P₀, edgeBal G x e + ∑ e ∈ H₀ ∩ P₀, edgeBal G x e := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter H₀ P₀), Finset.sdiff_union_inter]
    have hsum_P₀ : ∑ e ∈ P₀, edgeBal D' x e =
        ∑ e ∈ P₀ \ H₀, edgeBal D' x e + ∑ e ∈ H₀ ∩ P₀, edgeBal D' x e := by
      rw [Finset.inter_comm H₀ P₀, ← Finset.sum_union (Finset.disjoint_sdiff_inter P₀ H₀),
        Finset.sdiff_union_inter]
    have hP₀_sdiff_eq : ∑ e ∈ P₀ \ H₀, edgeBal D' x e = ∑ e ∈ P₀ \ H₀, edgeBal G x e :=
      Finset.sum_congr rfl fun e he ↦ by
        obtain ⟨heP, heH⟩ := Finset.mem_sdiff.mp he
        have heU : e ∉ UEdges := fun h ↦ heH (hP₀_inter e heP h)
        exact edgeBal_congr x (by simp [D', heU]) (by simp [D', heU])
    have hHP_eq : ∑ e ∈ H₀ ∩ P₀, edgeBal D' x e = -∑ e ∈ H₀ ∩ P₀, edgeBal G x e := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun e he ↦ by
        have heU : e ∈ UEdges := hH₀_sub (Finset.mem_inter.mp he).1
        exact edgeBal_swap x (by simp [D', heU]) (by simp [D', heU])
    have hval_H₀ : ∑ e ∈ H₀, edgeBal G x e =
        (k : ℤ) * ((if r = x then 1 else 0) - (if v = x then 1 else 0)) := by
      rw [Finset.sum_biUnion hPs₀_disj]
      calc ∑ p ∈ Ps₀, ∑ e ∈ edgeFinset p, edgeBal G x e
          = ∑ _ ∈ Ps₀, ((if r = x then (1 : ℤ) else 0) - (if v = x then 1 else 0)) :=
            Finset.sum_congr rfl fun p hp ↦
              sum_edgeBal_edgeFinset_of_isPath G (hP p (hPs_hit_fin.mem_toFinset.mp hp).1) x
        _ = (k : ℤ) * ((if r = x then 1 else 0) - (if v = x then 1 else 0)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hval_P₀ := sum_edgeBal_edgeFinset_of_isPath D' hP_res x
    change ∑ e ∈ H₀ \ P₀ ∪ P₀ \ H₀, edgeBal G x e = _
    rw [hsum_F_sym, ← add_zero (∑ e ∈ H₀ \ P₀, edgeBal G x e + ∑ e ∈ P₀ \ H₀, edgeBal G x e)]
    calc ∑ e ∈ H₀ \ P₀, edgeBal G x e + ∑ e ∈ P₀ \ H₀, edgeBal G x e + 0
        = (∑ e ∈ H₀ \ P₀, edgeBal G x e + ∑ e ∈ H₀ ∩ P₀, edgeBal G x e) +
          (∑ e ∈ P₀ \ H₀, edgeBal D' x e + ∑ e ∈ H₀ ∩ P₀, edgeBal D' x e) := by
          rw [hP₀_sdiff_eq, hHP_eq]; ring
      _ = ∑ e ∈ H₀, edgeBal G x e + ∑ e ∈ P₀, edgeBal D' x e := by rw [← hsum_H₀, ← hsum_P₀]
      _ = ((k : ℤ) + 1) * ((if r = x then 1 else 0) - (if v = x then 1 else 0)) := by
          rw [hval_H₀, hval_P₀]; ring
  have hnoin_F : ∀ e ∈ F_sym, G.tgt e ≠ r := fun e _ ↦ isRooted_tgt_ne hr e
  have hnoout_F : ∀ e ∈ F_sym, G.src e ≠ v := fun e heF hev ↦ by
    rcases Finset.mem_union.mp heF with heH | heP
    · obtain ⟨p, hp, hep⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp heH).1
      exact isPath_src_ne_end_of_mem_edgeSet (hP p (hPs_hit_fin.mem_toFinset.mp hp).1)
        (mem_edgeFinset.mp hep) hev
    · obtain ⟨heP₀, heH₀⟩ := Finset.mem_sdiff.mp heP
      have heU : e ∉ UEdges := fun h ↦ heH₀ (hP₀_inter e heP₀ h)
      exact isPath_src_ne_end_of_mem_edgeSet hP_res (mem_edgeFinset.mp heP₀)
        (by rw [resGraph_src, ite_eq_right heU]; exact hev)
  have hr_out_F : (F_sym.filter fun e ↦ G.src e = r).card = k + 1 := by
    have h1 := hbal_F_sym r
    rw [sum_edgeBal_eq_card_sub] at h1; simp only [hv, ↓reduceIte] at h1
    have hzin : (F_sym.filter fun e ↦ G.tgt e = r).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr hnoin_F)
    rw [hzin] at h1; omega
  have hv_in_F : (F_sym.filter fun e ↦ G.tgt e = v).card = k + 1 := by
    have h1 := hbal_F_sym v
    rw [sum_edgeBal_eq_card_sub] at h1; simp only [hv.symm, ↓reduceIte] at h1
    have hzout : (F_sym.filter fun e ↦ G.src e = v).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr hnoout_F)
    rw [hzout] at h1; omega
  have hbal_F : ∀ x, x ≠ r → x ≠ v →
      (F_sym.filter fun e ↦ G.src e = x).card = (F_sym.filter fun e ↦ G.tgt e = x).card := by
    intro x hxr hxv
    have h1 := hbal_F_sym x
    rw [sum_edgeBal_eq_card_sub] at h1; simp only [hxr.symm, hxv.symm, ↓reduceIte] at h1; omega
  obtain ⟨Q_set, hQfin, hQcard, hQpath, hQdisj, hQsub, hQr, hQv⟩ :=
    exists_paths_of_balanced_finset hv F_sym (k + 1) hnoin_F hnoout_F hr_out_F hv_in_F hbal_F
  let Qs : Set (ArrowWalk G.ArrowHom r v) := (Ps \ Ps_hit) ∪ Q_set
  have hdisj_PQ_sdiff : ∀ p ∈ Ps \ Ps_hit, ∀ q ∈ Q_set, Disjoint (edgeSet p) (edgeSet q) := by
    intro p hpP q hqQ
    rw [Set.disjoint_left]
    intro e hep heq
    rcases Finset.mem_union.mp (hQsub q hqQ heq) with heH | heP
    · obtain ⟨p', hp', hep'⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp heH).1
      have hp'_hit : p' ∈ Ps_hit := hPs_hit_fin.mem_toFinset.mp hp'
      exact Set.disjoint_left.mp (hdisj hpP.1 hp'_hit.1 fun h ↦ hpP.2 (h ▸ hp'_hit)) hep
        (mem_edgeFinset.mp hep')
    · exact hpP.2 ⟨hpP.1, Set.not_disjoint_iff.mpr ⟨e, hep,
        mem_edgeFinset.mp (Finset.mem_sdiff.mp heP).1⟩⟩
  have hPQ_disj_sdiff : Disjoint (Ps \ Ps_hit) Q_set := by
    rw [Set.disjoint_left]
    intro q hqP hqQ
    obtain ⟨e_q, he_q, _⟩ := exists_src_eq_start q hv.symm
    exact Set.disjoint_left.mp (hdisj_PQ_sdiff q hqP q hqQ) he_q he_q
  have hPs_sdiff_eq : Ps \ Qs = Ps_hit \ Q_set := by
    ext p
    by_cases hp_hit : p ∈ Ps_hit
    · simp only [Qs, Set.mem_sdiff, Set.mem_union, not_or]
      exact ⟨fun ⟨_, _, h2⟩ ↦ ⟨hp_hit, h2⟩, fun ⟨_, h2⟩ ↦ ⟨hp_hit.1, fun h ↦ h.2 hp_hit, h2⟩⟩
    · simp only [Qs, Set.mem_sdiff, Set.mem_union, not_or]
      exact ⟨fun ⟨hpP, h1, _⟩ ↦ (h1 ⟨hpP, hp_hit⟩).elim, fun ⟨h, _⟩ ↦ (hp_hit h).elim⟩
  have hQs_sdiff_eq : Qs \ Ps = Q_set \ Ps_hit := by
    ext q
    simp only [Qs, Set.mem_sdiff, Set.mem_union]
    exact ⟨fun ⟨hqU, hqP⟩ ↦ ⟨hqU.elim (fun h ↦ (hqP h.1).elim) id, fun h ↦ hqP h.1⟩,
      fun ⟨hqQ, hqhit⟩ ↦ ⟨Or.inr hqQ, fun hqP ↦
        Set.disjoint_left.mp hPQ_disj_sdiff ⟨hqP, hqhit⟩ hqQ⟩⟩
  have hfin_PQ : (Ps \ Qs).Finite := hPs_sdiff_eq ▸ hPs_hit_fin.sdiff
  have hfin_QP : (Qs \ Ps).Finite := hQs_sdiff_eq ▸ hQfin.sdiff
  have hcard_eq : (Qs \ Ps).ncard = (Ps \ Qs).ncard + 1 := by
    have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard Ps_hit Q_set hPs_hit_fin
    have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard Q_set Ps_hit hQfin
    rw [Set.inter_comm Q_set Ps_hit] at h2
    rw [← hPs_sdiff_eq, show Ps_hit.ncard = k from by
      rw [← hPs_hit_fin.coe_toFinset, Set.ncard_coe_finset]] at h1
    rw [← hQs_sdiff_eq, hQcard] at h2
    omega
  refine ⟨Qs, ?_, ?_, hfin_PQ, hfin_QP, hcard_eq, ?_, ?_⟩
  · rintro q (hq | hq); exacts [hP q hq.1, hQpath q hq]
  · rintro q₁ (hq₁ | hq₁) q₂ (hq₂ | hq₂) hne
    · exact hdisj hq₁.1 hq₂.1 hne
    · exact hdisj_PQ_sdiff q₁ hq₁ q₂ hq₂
    · exact (hdisj_PQ_sdiff q₂ hq₂ q₁ hq₁).symm
    · exact hQdisj hq₁ hq₂ hne
  · intro e hsr heU
    obtain ⟨p, hp, hep⟩ := Set.mem_iUnion₂.mp heU
    by_cases hphit : p ∈ Ps_hit
    · have heH : e ∈ H₀ := Finset.mem_biUnion.mpr
        ⟨p, hPs_hit_fin.mem_toFinset.mpr hphit, mem_edgeFinset.mpr hep⟩
      have heU' : e ∈ UEdges := hH₀_sub heH
      have he_not_P₀ : e ∉ P₀ := fun heP ↦
        isPath_tgt_ne_start_of_mem_edgeSet hP_res (mem_edgeFinset.mp heP)
          (by rw [resGraph_tgt, ite_eq_left heU']; exact hsr)
      obtain ⟨q, hq, heq⟩ :=
        hQr e (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨heH, he_not_P₀⟩)) hsr
      exact Set.mem_iUnion₂.mpr ⟨q, Or.inr hq, heq⟩
    · exact Set.mem_iUnion₂.mpr ⟨p, Or.inl ⟨hp, hphit⟩, hep⟩
  · intro e htv heU
    obtain ⟨p, hp, hep⟩ := Set.mem_iUnion₂.mp heU
    by_cases hphit : p ∈ Ps_hit
    · have heH : e ∈ H₀ := Finset.mem_biUnion.mpr
        ⟨p, hPs_hit_fin.mem_toFinset.mpr hphit, mem_edgeFinset.mpr hep⟩
      have heU' : e ∈ UEdges := hH₀_sub heH
      have he_not_P₀ : e ∉ P₀ := fun heP ↦
        isPath_src_ne_end_of_mem_edgeSet hP_res (mem_edgeFinset.mp heP)
          (by rw [resGraph_src, ite_eq_left heU']; exact htv)
      obtain ⟨q, hq, heq⟩ :=
        hQv e (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨heH, he_not_P₀⟩)) htv
      exact Set.mem_iUnion₂.mpr ⟨q, Or.inr hq, heq⟩
    · exact Set.mem_iUnion₂.mpr ⟨p, Or.inl ⟨hp, hphit⟩, hep⟩

/-- For any `r`-rooted directed multigraph `G`, vertex `v ≠ r`, and system `Ps` of pairwise
edge-disjoint simple `r`–`v` paths, at least one of `OptionI G r v Ps` or `OptionII G r v Ps`
holds. -/
theorem optionI_or_optionII (G : DirectedMultigraph V E) {r v : V}
    (hr : G.IsRooted r) (hv : v ≠ r) {Ps : Set (ArrowWalk G.ArrowHom r v)}
    (hP : ∀ p ∈ Ps, p.IsPath)
    (hdisj : Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q))) :
    OptionI G r v Ps ∨ OptionII G r v Ps := by
  by_cases hreach : Nonempty (ArrowWalk (resGraph G (⋃ p ∈ Ps, edgeSet p)).ArrowHom r v)
  · exact Or.inl (optionI_of_reachable_resGraph hr hv hP hdisj hreach.some)
  · exact Or.inr (optionII_of_not_reachable_resGraph ⟨fun w ↦ hreach ⟨w⟩⟩)

/-- **Augmenting Path Dichotomy** (`Xor` form): for any `r`-rooted directed multigraph `G`, vertex
`v ≠ r`, and system `Ps` of pairwise edge-disjoint simple `r`–`v` paths, `OptionI G r v Ps` and
`OptionII G r v Ps` satisfy `Xor (OptionI G r v Ps) (OptionII G r v Ps)`. -/
theorem augmenting_path_dichotomy (G : DirectedMultigraph V E) {r v : V}
    (hr : G.IsRooted r) (hv : v ≠ r) {Ps : Set (ArrowWalk G.ArrowHom r v)}
    (hP : ∀ p ∈ Ps, p.IsPath)
    (hdisj : Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q))) :
    Xor (OptionI G r v Ps) (OptionII G r v Ps) := by
  have hexcl := not_optionI_and_optionII G (r := r) (v := v) (Ps := Ps)
  rcases optionI_or_optionII G hr hv hP hdisj with hI | hII
  · exact Or.inl ⟨hI, fun hII ↦ hexcl ⟨hI, hII⟩⟩
  · exact Or.inr ⟨hII, fun hI ↦ hexcl ⟨hI, hII⟩⟩

/-- Disjunctive exclusive form of `augmenting_path_dichotomy`: either `OptionI G r v Ps` holds and
`OptionII G r v Ps` fails, or `OptionI G r v Ps` fails and `OptionII G r v Ps` holds. -/
theorem augmenting_path_dichotomy_or (G : DirectedMultigraph V E) {r v : V}
    (hr : G.IsRooted r) (hv : v ≠ r) {Ps : Set (ArrowWalk G.ArrowHom r v)}
    (hP : ∀ p ∈ Ps, p.IsPath)
    (hdisj : Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q))) :
    (OptionI G r v Ps ∧ ¬ OptionII G r v Ps) ∨
      (¬ OptionI G r v Ps ∧ OptionII G r v Ps) := by
  rcases augmenting_path_dichotomy G hr hv hP hdisj with ⟨hI, hII⟩ | ⟨hII, hI⟩
  · exact Or.inl ⟨hI, hII⟩
  · exact Or.inr ⟨hI, hII⟩

/-- If `OptionI G r v Ps` holds for a system `Ps` of pairwise edge-disjoint simple `r`–`v` paths
(`v ≠ r`) that misses at most one single edge `e₀` of `inEdgesAt G Set.univ v`, then the full
in-edge set `inEdgesAt G Set.univ v` is coverable from `r`. -/
theorem isCoverable_of_optionI_sdiff_singleton (G : DirectedMultigraph V E) {r v : V}
    (hv : v ≠ r) {Ps : Set (ArrowWalk G.ArrowHom r v)}
    (hP : ∀ p ∈ Ps, p.IsPath)
    (hdisj : Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)))
    {e₀ : E} (hmiss : inEdgesAt G Set.univ v \ (⋃ p ∈ Ps, edgeSet p) ⊆ {e₀})
    (hI : OptionI G r v Ps) :
    IsCoverable G r v (inEdgesAt G Set.univ v) := by
  classical
  obtain ⟨Qs, hQ, hQdisj, hfinPQ, hfinQP, hcard, -, hcov_v⟩ := hI
  have huniq_P : ∀ p ∈ Ps, ∃! e : E, e ∈ edgeSet p ∧ G.tgt e = v :=
    fun p hp ↦ isPath_exists_unique_tgt_eq_end (hP p hp) hv.symm
  have huniq_Q : ∀ q ∈ Qs, ∃! e : E, e ∈ edgeSet q ∧ G.tgt e = v :=
    fun q hq ↦ isPath_exists_unique_tgt_eq_end (hQ q hq) hv.symm
  obtain ⟨hv_sub, -, hv_card⟩ := ncard_prop_edgeSet_sdiff_eq_one hdisj hQdisj
    hfinPQ hfinQP hcard (fun e ↦ G.tgt e = v) huniq_P huniq_Q hcov_v
  obtain ⟨e₁, he₁Q, he₁P⟩ := Set.nonempty_of_ncard_ne_zero (by omega :
    ({e | G.tgt e = v ∧ e ∈ ⋃ q ∈ Qs, edgeSet q} \
      {e | G.tgt e = v ∧ e ∈ ⋃ p ∈ Ps, edgeSet p}).ncard ≠ 0)
  have he₁_eq : e₁ = e₀ :=
    Set.mem_singleton_iff.mp (hmiss ⟨⟨Set.mem_univ _, he₁Q.1⟩, fun heP ↦ he₁P ⟨he₁Q.1, heP⟩⟩)
  refine ⟨Set.Subset.rfl, Qs, hQ, hQdisj, fun e he ↦ ?_⟩
  by_cases heP : e ∈ ⋃ p ∈ Ps, edgeSet p
  · exact (hv_sub ⟨he.2, heP⟩).2
  · have hee : e = e₀ := Set.mem_singleton_iff.mp (hmiss ⟨he, heP⟩)
    exact hee ▸ he₁_eq ▸ he₁Q.2

end ResidualAndDichotomy

end Papers.arxiv_2602_01184
