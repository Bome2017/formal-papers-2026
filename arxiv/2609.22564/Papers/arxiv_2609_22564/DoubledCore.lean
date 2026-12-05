module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, "Generating Dicke State
   Graphs", arXiv:2609.22564 (v1), https://arxiv.org/abs/2609.22564. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Papers.arxiv_2609_22564.ExperimentGraph
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

/-!
# Doubled Complete Core Gadget and Coincidence Enumeration

This module formalizes the doubled complete core gadget on an arbitrary finite or infinite signal
path type `A`, its excitation-balancedness, canonical pairing classification, and coincidence
enumeration:
1. Oriented crystal index type `CoreEdge A` and doubled complete core experiment graph
   `doubledCoreGraph A`, with parallel crystal pairs `{⟨(i, j), hij⟩, ⟨(j, i), hij.symm⟩}`,
   crystal count `|A| * (|A| - 1)`, excitation yield `1`, and excitation-balancedness.
2. Canonical bijection `coreCoincidenceEquiv A` between coincidences of `doubledCoreGraph A` and
   pairs `⟨S, f⟩` consisting of an excited signal subset `S : Finset A` and a pairing bijection
   `f : S ≃ {x : A // x ∉ S}`.
3. Coincidence enumeration `(2 * m)! / m ! = 2 ^ m * (2 * m - 1)‼` when `|A| = 2 * m`
   (`card_coreCoincidence_eq_div`, `card_coreCoincidence`) and emptiness when `|A|` is odd via
   `coreCoincidenceToPerfectMatching`.

## Main declarations

- `Papers.arxiv_2609_22564.CoreEdge`, `Papers.arxiv_2609_22564.doubledCoreGraph`,
  `Papers.arxiv_2609_22564.card_coreEdge`,
  `Papers.arxiv_2609_22564.doubledCoreGraph_parallel_crystals`,
  `Papers.arxiv_2609_22564.doubledCoreGraph_isExcitationBalanced`,
  `Papers.arxiv_2609_22564.coreCoincidenceEquiv`,
  `Papers.arxiv_2609_22564.mem_registeredSet_coreCoincidenceEquiv_symm`,
  `Papers.arxiv_2609_22564.two_pow_mul_doubleFactorial_eq_div`,
  `Papers.arxiv_2609_22564.card_coreCoincidence_eq_div`,
  `Papers.arxiv_2609_22564.card_coreCoincidence`,
  `Papers.arxiv_2609_22564.coreCoincidenceToPerfectMatching`,
  `Papers.arxiv_2609_22564.isEmpty_coreCoincidence_of_odd`: doubled complete core gadget,
  excitation balance, canonical pairing equivalence, and coincidence enumeration.

## Source correspondence

- `main.tex` (`arXiv:2609.22564v1`, Section 3,
  ):
  -  and Section 3 prose: `CoreEdge`, `doubledCoreGraph`, `card_coreEdge`,
    `doubledCoreGraph_parallel_crystals`, `doubledCoreGraph_excitedArms`,
    `doubledCoreGraph_excitationYield`, `doubledCoreGraph_isExcitationBalanced`,
    `doubledCoreGraph_isSingleExcitation`, `coreCoincidenceEquiv`,
    `mem_registeredSet_coreCoincidenceEquiv_symm`, `two_pow_mul_doubleFactorial_eq_div`,
    `card_coreCoincidence_eq_div`, `card_coreCoincidence`, `coreCoincidenceToPerfectMatching`,
    `isEmpty_coreCoincidence_of_odd`

## Formalization Notes

None.
-/

public section

open scoped Graph

namespace Papers.arxiv_2609_22564

/-! ### Doubled Complete Core Gadget -/

/-- Oriented crystal index `(i, j)` with `i ≠ j` in the doubled complete core gadget on `A`: each
unordered pair `{i, j}` carries two parallel crystals, one emitting $|1_i, 0_j\rangle$ and the
other emitting $|0_i, 1_j\rangle$. -/
abbrev CoreEdge (A : Type*) : Type _ :=
  {p : A × A // p.1 ≠ p.2}

/-- The doubled complete core experiment graph on signal path type `A`: every ordered pair
`e = ⟨(i, j), hij⟩` of distinct paths gives a crystal linking `i` and `j` that emits an excited
photon $|1\rangle$ into `i` (`e.1.1`) and a ground-state photon $|0\rangle$ into `j` (`e.1.2`). -/
@[expose]
noncomputable def doubledCoreGraph (A : Type*) : ExperimentGraph A (CoreEdge A) where
  graph := graphOfEndpoints fun e : CoreEdge A ↦ e.1
  loopless := (graphOfEndpoints_loopless_iff _).mpr fun e ↦ e.2
  armColor e v := by
    classical
    exact if v = e.1.1 then .excited else .ground
  armColor_of_not_inc e v hinc := by
    classical
    rw [graphOfEndpoints_inc_iff] at hinc
    push Not at hinc
    simp [hinc.1]

/-- The vertex set of `doubledCoreGraph A` is `Set.univ`. -/
@[simp]
theorem doubledCoreGraph_vertexSet (A : Type*) : V((doubledCoreGraph A).graph) = Set.univ := rfl

/-- The edge set of `doubledCoreGraph A` is `Set.univ`. -/
@[simp]
theorem doubledCoreGraph_edgeSet (A : Type*) : E((doubledCoreGraph A).graph) = Set.univ := rfl

/-- Binary incidence in `doubledCoreGraph A`: crystal `e` links `x` and `y` if and only if
`s(x, y) = s(e.1.1, e.1.2)`. -/
@[simp]
theorem doubledCoreGraph_isLink_iff (A : Type*) (e : CoreEdge A) (x y : A) :
    (doubledCoreGraph A).graph.IsLink e x y ↔ s(x, y) = s(e.1.1, e.1.2) := Iff.rfl

/-- Unary incidence in `doubledCoreGraph A`: crystal `e` is incident to `x` if and only if
`x = e.1.1 ∨ x = e.1.2`. -/
@[simp]
theorem doubledCoreGraph_inc_iff (A : Type*) (e : CoreEdge A) (x : A) :
    (doubledCoreGraph A).graph.Inc e x ↔ x = e.1.1 ∨ x = e.1.2 :=
  graphOfEndpoints_inc_iff _ e x

/-- Half-edge photon mode emitted by crystal `e` into path `v` in `doubledCoreGraph A`. -/
@[simp, grind =]
theorem doubledCoreGraph_armColor_apply (A : Type*) [DecidableEq A]
    (e : CoreEdge A) (v : A) :
    (doubledCoreGraph A).armColor e v = if v = e.1.1 then .excited else .ground := by
  classical
  dsimp only [doubledCoreGraph]
  split_ifs <;> simp

/-- A finite signal set `A` has `|A| * (|A| - 1)` crystals in `doubledCoreGraph A`. -/
theorem card_coreEdge (A : Type*) [Fintype A] [DecidableEq A] :
    Fintype.card (CoreEdge A) = Fintype.card A * (Fintype.card A - 1) := by
  have hdiag : Fintype.card {p : A × A // p.1 = p.2} = Fintype.card A := by
    refine Fintype.card_congr ⟨fun p ↦ p.1.1, fun a ↦ ⟨(a, a), rfl⟩, ?_, fun _ ↦ rfl⟩
    rintro ⟨⟨a, b⟩, hab⟩
    dsimp only at hab
    subst hab
    rfl
  rw [Fintype.card_subtype_compl, Fintype.card_prod, hdiag, Nat.mul_sub_one]

/-- Active edges linking two distinct signal paths `i ≠ j` in `doubledCoreGraph A` are precisely
the two parallel crystals `⟨(i, j), hij⟩` and `⟨(j, i), hij.symm⟩`. -/
theorem doubledCoreGraph_isLink_pair_iff {A : Type*} {i j : A} (hij : i ≠ j) (e : CoreEdge A) :
    (doubledCoreGraph A).graph.IsLink e i j ↔
      e = ⟨(i, j), hij⟩ ∨ e = ⟨(j, i), hij.symm⟩ := by
  rw [doubledCoreGraph_isLink_iff, Sym2.eq_iff]
  constructor
  · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
    · exact Or.inl (Subtype.ext (Prod.ext hi.symm hj.symm))
    · exact Or.inr (Subtype.ext (Prod.ext hj.symm hi.symm))
  · rintro (rfl | rfl) <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩]

/-- Parallel crystal characterization for `doubledCoreGraph A`: for any distinct paths `i ≠ j`,
there are two distinct parallel crystals linking `i` and `j`, one emitting $|1_i, 0_j\rangle$ and
the other emitting $|0_i, 1_j\rangle$. -/
theorem doubledCoreGraph_parallel_crystals {A : Type*} {i j : A} (hij : i ≠ j) :
    (⟨(i, j), hij⟩ : CoreEdge A) ≠ ⟨(j, i), hij.symm⟩ ∧
      (∀ e : CoreEdge A, (doubledCoreGraph A).graph.IsLink e i j ↔
        e = ⟨(i, j), hij⟩ ∨ e = ⟨(j, i), hij.symm⟩) ∧
      (doubledCoreGraph A).armColor ⟨(i, j), hij⟩ i = .excited ∧
      (doubledCoreGraph A).armColor ⟨(i, j), hij⟩ j = .ground ∧
      (doubledCoreGraph A).armColor ⟨(j, i), hij.symm⟩ i = .ground ∧
      (doubledCoreGraph A).armColor ⟨(j, i), hij.symm⟩ j = .excited := by
  classical
  refine ⟨fun h ↦ hij (Prod.ext_iff.mp (Subtype.ext_iff.mp h)).1,
    doubledCoreGraph_isLink_pair_iff hij, by simp, by simp [hij.symm], by simp [hij], by simp⟩

/-- The excited arm set of crystal `e` in `doubledCoreGraph A` is `{e.1.1}`. -/
@[simp]
theorem doubledCoreGraph_excitedArms (A : Type*) (e : CoreEdge A) :
    (doubledCoreGraph A).excitedArms e = {e.1.1} := by
  classical
  ext v
  simp only [ExperimentGraph.mem_excitedArms_iff, doubledCoreGraph_inc_iff,
    doubledCoreGraph_armColor_apply, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, h⟩
    by_contra hv
    simp only [hv, ↓reduceIte] at h
    exact absurd h (by decide)
  · rintro rfl
    simp

/-- Every crystal in `doubledCoreGraph A` has excitation yield `1`. -/
@[simp]
theorem doubledCoreGraph_excitationYield (A : Type*) (e : CoreEdge A) :
    (doubledCoreGraph A).excitationYield e = 1 := by
  rw [ExperimentGraph.excitationYield_def, doubledCoreGraph_excitedArms, Set.ncard_singleton]

/-- The doubled complete core gadget `doubledCoreGraph A` is excitation-balanced. -/
theorem doubledCoreGraph_isExcitationBalanced (A : Type*) :
    (doubledCoreGraph A).IsExcitationBalanced :=
  (ExperimentGraph.isExcitationBalanced_def _).mpr fun e _ ↦ doubledCoreGraph_excitationYield A e

/-- The doubled complete core gadget `doubledCoreGraph A` is single-excitation. -/
theorem doubledCoreGraph_isSingleExcitation (A : Type*) :
    (doubledCoreGraph A).IsSingleExcitation :=
  (doubledCoreGraph_isExcitationBalanced A).isSingleExcitation

private noncomputable def coreFeed {A : Type*} (M : (doubledCoreGraph A).Coincidence)
    (a : A) : CoreEdge A :=
  ((doubledCoreGraph A).feedingCrystal M ⟨a, Set.mem_univ a⟩).1

private lemma coreFeed_mem {A : Type*} (M : (doubledCoreGraph A).Coincidence) (a : A) :
    (doubledCoreGraph A).feedingCrystal M ⟨a, Set.mem_univ a⟩ ∈ M.1 :=
  (doubledCoreGraph A).feedingCrystal_mem M ⟨a, Set.mem_univ a⟩

private lemma inc_coreFeed {A : Type*} (M : (doubledCoreGraph A).Coincidence) (a : A) :
    (doubledCoreGraph A).graph.Inc (coreFeed M a) a :=
  (doubledCoreGraph A).inc_feedingCrystal M ⟨a, Set.mem_univ a⟩

private lemma coreFeed_eq_of_inc {A : Type*} (M : (doubledCoreGraph A).Coincidence)
    {e : E((doubledCoreGraph A).graph)} (he : e ∈ M.1) {a : A}
    (hea : (doubledCoreGraph A).graph.Inc e.1 a) :
    coreFeed M a = e.1 :=
  congrArg Subtype.val
    ((doubledCoreGraph A).eq_feedingCrystal_of_inc M he (v := ⟨a, Set.mem_univ a⟩) hea).symm

private lemma coreFeed_eq_coreFeed_of_inc {A : Type*} (M : (doubledCoreGraph A).Coincidence)
    {a b : A} (hinc : (doubledCoreGraph A).graph.Inc (coreFeed M a) b) :
    coreFeed M b = coreFeed M a :=
  coreFeed_eq_of_inc M (coreFeed_mem M a) hinc

private lemma mem_registeredSet_iff_coreFeed_fst {A : Type*}
    (M : (doubledCoreGraph A).Coincidence) (a : A) :
    a ∈ (doubledCoreGraph A).registeredSet M ↔ (coreFeed M a).1.1 = a := by
  classical
  rw [(doubledCoreGraph A).mem_registeredSet_iff_feedingCrystal M ⟨a, Set.mem_univ a⟩]
  change (doubledCoreGraph A).armColor (coreFeed M a) a = .excited ↔ _
  rw [doubledCoreGraph_armColor_apply]
  split_ifs with h
  · exact ⟨fun _ ↦ h.symm, fun _ ↦ rfl⟩
  · exact ⟨fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h'.symm h⟩

private lemma coreFeed_fst_eq_of_mem {A : Type*} (M : (doubledCoreGraph A).Coincidence)
    {a : A} (ha : a ∈ (doubledCoreGraph A).registeredSet M) : (coreFeed M a).1.1 = a :=
  (mem_registeredSet_iff_coreFeed_fst M a).mp ha

private lemma coreFeed_snd_notMem_of_mem {A : Type*} (M : (doubledCoreGraph A).Coincidence)
    (a : A) : (coreFeed M a).1.2 ∉ (doubledCoreGraph A).registeredSet M := by
  let b := (coreFeed M a).1.2
  have hfeed := coreFeed_eq_coreFeed_of_inc M
    ((doubledCoreGraph_inc_iff A (coreFeed M a) b).mpr (Or.inr rfl))
  intro hb
  have hfst := coreFeed_fst_eq_of_mem M hb
  rw [hfeed] at hfst
  exact (coreFeed M a).2 hfst

private lemma coreFeed_snd_eq_of_notMem {A : Type*} (M : (doubledCoreGraph A).Coincidence)
    {b : A} (hb : b ∉ (doubledCoreGraph A).registeredSet M) : (coreFeed M b).1.2 = b := by
  rcases (doubledCoreGraph_inc_iff A (coreFeed M b) b).mp (inc_coreFeed M b) with h | h
  · exact False.elim (hb ((mem_registeredSet_iff_coreFeed_fst M b).mpr h.symm))
  · exact h.symm

private lemma coreFeed_fst_mem_of_notMem {A : Type*} (M : (doubledCoreGraph A).Coincidence)
    (b : A) : (coreFeed M b).1.1 ∈ (doubledCoreGraph A).registeredSet M := by
  let a := (coreFeed M b).1.1
  have hfeed := coreFeed_eq_coreFeed_of_inc M
    ((doubledCoreGraph_inc_iff A (coreFeed M b) a).mpr (Or.inl rfl))
  exact (mem_registeredSet_iff_coreFeed_fst M a).mpr (by rw [hfeed])

private noncomputable def coreExcitedFinset {A : Type*} [Fintype A]
    (M : (doubledCoreGraph A).Coincidence) : Finset A := by
  classical
  exact Finset.univ.filter fun a ↦ a ∈ (doubledCoreGraph A).registeredSet M

private lemma mem_coreExcitedFinset_iff {A : Type*} [Fintype A]
    (M : (doubledCoreGraph A).Coincidence) (a : A) :
    a ∈ coreExcitedFinset M ↔ a ∈ (doubledCoreGraph A).registeredSet M := by
  classical
  simp [coreExcitedFinset]

private noncomputable def corePairingOfCoincidence {A : Type*} [Fintype A]
    (M : (doubledCoreGraph A).Coincidence) :
    coreExcitedFinset M ≃ {x : A // x ∉ coreExcitedFinset M} where
  toFun u := ⟨(coreFeed M u.1).1.2, by
    rw [mem_coreExcitedFinset_iff]
    exact coreFeed_snd_notMem_of_mem M u.1⟩
  invFun x := ⟨(coreFeed M x.1).1.1, by
    rw [mem_coreExcitedFinset_iff]
    exact coreFeed_fst_mem_of_notMem M x.1⟩
  left_inv u := by
    ext
    change (coreFeed M (coreFeed M u.1).1.2).1.1 = u.1
    have hfeed := coreFeed_eq_coreFeed_of_inc M
      ((doubledCoreGraph_inc_iff A (coreFeed M u.1) _).mpr (Or.inr rfl))
    rw [hfeed, coreFeed_fst_eq_of_mem M ((mem_coreExcitedFinset_iff M u.1).mp u.2)]
  right_inv x := by
    ext
    change (coreFeed M (coreFeed M x.1).1.1).1.2 = x.1
    have hx : x.1 ∉ (doubledCoreGraph A).registeredSet M := by
      simpa [mem_coreExcitedFinset_iff] using x.2
    have hfeed := coreFeed_eq_coreFeed_of_inc M
      ((doubledCoreGraph_inc_iff A (coreFeed M x.1) _).mpr (Or.inl rfl))
    rw [hfeed, coreFeed_snd_eq_of_notMem M hx]

private def coreEdgeOfPairing {A : Type*} (S : Finset A)
    (f : S ≃ {x : A // x ∉ S}) (u : S) : CoreEdge A :=
  ⟨(u.1, (f u).1), fun (h : u.1 = (f u).1) ↦ (f u).2 (h ▸ u.2)⟩

private def coreEdgeSetOfPairing {A : Type*} (S : Finset A)
    (f : S ≃ {x : A // x ∉ S}) : Set E((doubledCoreGraph A).graph) :=
  {e | ∃ u : S, e.1 = coreEdgeOfPairing S f u}

private lemma coreEdgeSetOfPairing_isPerfectMatching {A : Type*} (S : Finset A)
    (f : S ≃ {x : A // x ∉ S}) :
    (doubledCoreGraph A).graph.IsPerfectMatching (coreEdgeSetOfPairing S f) := by
  rw [Graph.isPerfectMatching_def, Graph.isMatching_def]
  refine ⟨⟨fun e _ x hloop ↦ (doubledCoreGraph A).loopless.not_isLoopAt e.1 x hloop, ?_⟩, ?_⟩
  · rintro e ⟨u₁, hu₁⟩ e' ⟨u₂, hu₂⟩ hee' x ⟨hxe, hxe'⟩
    rw [doubledCoreGraph_inc_iff, hu₁] at hxe
    rw [doubledCoreGraph_inc_iff, hu₂] at hxe'
    apply hee'
    apply Subtype.ext
    rw [hu₁, hu₂]
    rcases hxe with rfl | rfl <;> rcases hxe' with h | h
    · exact congrArg (coreEdgeOfPairing S f) (Subtype.ext h)
    · change u₁.1 = (f u₂).1 at h
      exact False.elim ((f u₂).2 (h ▸ u₁.2))
    · change (f u₁).1 = u₂.1 at h
      exact False.elim ((f u₁).2 (h.symm ▸ u₂.2))
    · exact congrArg (coreEdgeOfPairing S f) (f.injective (Subtype.ext h))
  · intro v
    classical
    by_cases hv : v.1 ∈ S
    · exact ⟨⟨coreEdgeOfPairing S f ⟨v.1, hv⟩, Set.mem_univ _⟩, ⟨⟨v.1, hv⟩, rfl⟩,
        (doubledCoreGraph_inc_iff A _ v.1).mpr (Or.inl rfl)⟩
    · let y : {x : A // x ∉ S} := ⟨v.1, hv⟩
      exact ⟨⟨coreEdgeOfPairing S f (f.symm y), Set.mem_univ _⟩, ⟨f.symm y, rfl⟩,
        (doubledCoreGraph_inc_iff A _ v.1).mpr
          (Or.inr (congrArg Subtype.val (f.apply_symm_apply y)).symm)⟩

private def coreCoincidenceOfPairing {A : Type*} (S : Finset A)
    (f : S ≃ {x : A // x ∉ S}) : (doubledCoreGraph A).Coincidence :=
  ⟨coreEdgeSetOfPairing S f, coreEdgeSetOfPairing_isPerfectMatching S f⟩

private lemma mem_registeredSet_coreCoincidenceOfPairing {A : Type*} (S : Finset A)
    (f : S ≃ {x : A // x ∉ S}) (v : A) :
    v ∈ (doubledCoreGraph A).registeredSet (coreCoincidenceOfPairing S f) ↔ v ∈ S := by
  rw [ExperimentGraph.mem_registeredSet_iff]
  constructor
  · rintro ⟨e, ⟨u, hu⟩, hv⟩
    simp only [doubledCoreGraph_excitedArms, Set.mem_singleton_iff] at hv
    rw [hv, hu]
    exact u.2
  · exact fun hv ↦ ⟨⟨coreEdgeOfPairing S f ⟨v, hv⟩, Set.mem_univ _⟩, ⟨⟨v, hv⟩, rfl⟩,
      by simp [coreEdgeOfPairing]⟩

private lemma sigma_pairing_ext {A : Type*} {S₁ S₂ : Finset A} (hS : S₁ = S₂)
    (f₁ : S₁ ≃ {x : A // x ∉ S₁}) (f₂ : S₂ ≃ {x : A // x ∉ S₂})
    (hf : ∀ u : S₁, (f₁ u).1 = (f₂ ⟨u.1, hS ▸ u.2⟩).1) :
    (⟨S₁, f₁⟩ : Σ S : Finset A, S ≃ {x : A // x ∉ S}) = ⟨S₂, f₂⟩ := by
  subst hS; congr 1; ext u; exact hf u

/-- Canonical bijection between coincidences of `doubledCoreGraph A` and pairs `⟨S, f⟩`
consisting of the excited subset `S : Finset A` and a bijection `f : S ≃ {x : A // x ∉ S}`
pairing each excited signal path `u ∈ S` with its unique ground-state partner `f u ∉ S`. -/
noncomputable def coreCoincidenceEquiv (A : Type*) [Fintype A] :
    (doubledCoreGraph A).Coincidence ≃ Σ S : Finset A, (S ≃ {x : A // x ∉ S}) where
  toFun M := ⟨coreExcitedFinset M, corePairingOfCoincidence M⟩
  invFun p := coreCoincidenceOfPairing p.1 p.2
  left_inv M := by
    ext e
    change (∃ u : coreExcitedFinset M,
      e.1 = coreEdgeOfPairing (coreExcitedFinset M) (corePairingOfCoincidence M) u) ↔ e ∈ M.1
    constructor
    · rintro ⟨u, hu⟩
      have hu_mem := (mem_coreExcitedFinset_iff M u.1).mp u.2
      have hfeed_eq : e.1 = coreFeed M u.1 :=
        Subtype.ext (by rw [hu]; exact Prod.ext (coreFeed_fst_eq_of_mem M hu_mem).symm rfl)
      exact (Subtype.ext hfeed_eq :
        e = (doubledCoreGraph A).feedingCrystal M ⟨u.1, Set.mem_univ u.1⟩) ▸ coreFeed_mem M u.1
    · intro he
      let u : A := e.1.1.1
      have hfeed := coreFeed_eq_of_inc M he ((doubledCoreGraph_inc_iff A e.1 u).mpr (Or.inl rfl))
      have hu_reg : u ∈ (doubledCoreGraph A).registeredSet M :=
        (ExperimentGraph.mem_registeredSet_iff _ _ _).mpr ⟨e, he, by simp [u]⟩
      refine ⟨⟨u, (mem_coreExcitedFinset_iff M u).mpr hu_reg⟩, Subtype.ext ?_⟩
      dsimp only [corePairingOfCoincidence, coreEdgeOfPairing]
      change e.1.1 = (u, (coreFeed M u).1.2)
      rw [hfeed]
  right_inv p := by
    rcases p with ⟨S, f⟩
    let M := coreCoincidenceOfPairing S f
    have hS : coreExcitedFinset M = S := by
      ext v
      rw [mem_coreExcitedFinset_iff, mem_registeredSet_coreCoincidenceOfPairing]
    refine sigma_pairing_ext hS (corePairingOfCoincidence M) f fun u ↦ ?_
    let u' : S := ⟨u.1, hS ▸ u.2⟩
    let e : E((doubledCoreGraph A).graph) := ⟨coreEdgeOfPairing S f u', Set.mem_univ _⟩
    have hfeed := coreFeed_eq_of_inc M ⟨u', rfl⟩
      ((doubledCoreGraph_inc_iff A e.1 u.1).mpr (Or.inl rfl))
    dsimp only [corePairingOfCoincidence]
    change (coreFeed M u.1).1.2 = (f u').1
    rw [hfeed]
    rfl

/-- The registered excitation set of `(coreCoincidenceEquiv A).symm ⟨S, f⟩` equals `(S : Set A)`.
-/
@[simp]
theorem mem_registeredSet_coreCoincidenceEquiv_symm (A : Type*) [Fintype A]
    (S : Finset A) (f : S ≃ {x : A // x ∉ S}) :
    (doubledCoreGraph A).registeredSet ((coreCoincidenceEquiv A).symm ⟨S, f⟩) = (S : Set A) := by
  ext v
  exact (mem_registeredSet_coreCoincidenceOfPairing S f v).trans Finset.mem_coe.symm

section CoreEnumeration

open scoped Nat

private lemma doubleFactorial_mul_two_pow_mul_factorial (m : ℕ) :
    (2 * m - 1)‼ * 2 ^ m * m ! = (2 * m)! := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2m : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have h2m2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2m, Nat.doubleFactorial_add_one (2 * m), h2m2, Nat.factorial_succ (2 * m + 1),
      Nat.factorial_succ (2 * m), Nat.factorial_succ m, pow_succ]
    calc
      (2 * m + 1) * (2 * m - 1)‼ * (2 ^ m * 2) * ((m + 1) * m !)
          = (2 * (m + 1)) * ((2 * m + 1) * ((2 * m - 1)‼ * 2 ^ m * m !)) := by ring
      _ = (2 * (m + 1)) * ((2 * m + 1) * (2 * m)!) := by rw [ih]

/-- Double-factorial identity `2 ^ m * (2 * m - 1)‼ = (2 * m)! / m !`. -/
theorem two_pow_mul_doubleFactorial_eq_div (m : ℕ) :
    2 ^ m * (2 * m - 1)‼ = (2 * m)! / m ! :=
  Nat.eq_div_of_mul_eq_left (Nat.factorial_pos m).ne'
    (by rw [mul_comm (2 ^ m), doubleFactorial_mul_two_pow_mul_factorial m])

/-- The number of coincidences of `doubledCoreGraph A` when `|A| = 2 * m` equals
`(2 * m)! / m !`. -/
theorem card_coreCoincidence_eq_div (A : Type*) [Fintype A] [DecidableEq A] {m : ℕ}
    (hA : Fintype.card A = 2 * m) :
    Fintype.card (doubledCoreGraph A).Coincidence = (2 * m)! / m ! := by
  rw [Fintype.card_congr (coreCoincidenceEquiv A), Fintype.card_sigma]
  have hterm : ∀ S : Finset A,
      Fintype.card (S ≃ {x : A // x ∉ S}) = if S.card = m then m ! else 0 := by
    intro S
    have hcompl : Fintype.card {x : A // x ∉ S} = 2 * m - S.card := by
      rw [Fintype.card_subtype_compl, hA, Fintype.card_coe]
    have hle : S.card ≤ 2 * m := hA ▸ S.card_le_univ
    split_ifs with hSm
    · have heq : Fintype.card S = Fintype.card {x : A // x ∉ S} := by
        rw [Fintype.card_coe, hcompl, hSm]; omega
      let e := Fintype.equivOfCardEq heq
      rw [Fintype.card_congr ((Equiv.refl S).equivCongr e.symm), Fintype.card_perm,
        Fintype.card_coe, hSm]
    · have hne : Fintype.card S ≠ Fintype.card {x : A // x ∉ S} := by
        rw [Fintype.card_coe, hcompl]; omega
      have hempty : IsEmpty (S ≃ {x : A // x ∉ S}) := ⟨fun e ↦ hne (Fintype.card_congr e)⟩
      exact Fintype.card_eq_zero
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hfilter : (Finset.univ.filter fun S : Finset A ↦ S.card = m) =
      Finset.univ.powersetCard m := by ext S; simp
  rw [hfilter, Finset.card_powersetCard, Finset.card_univ, hA]
  refine Nat.eq_div_of_mul_eq_left (Nat.factorial_pos m).ne' ?_
  have hchoose := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  rwa [show 2 * m - m = m by omega] at hchoose

/-- The number of coincidences of `doubledCoreGraph A` when `|A| = 2 * m` equals
`2 ^ m * (2 * m - 1)‼`. -/
theorem card_coreCoincidence (A : Type*) [Fintype A] [DecidableEq A] {m : ℕ}
    (hA : Fintype.card A = 2 * m) :
    Fintype.card (doubledCoreGraph A).Coincidence = 2 ^ m * (2 * m - 1)‼ := by
  rw [card_coreCoincidence_eq_div A hA, two_pow_mul_doubleFactorial_eq_div m]

end CoreEnumeration

/-- The underlying fixed-point-free involution (`TauCeti.PerfectMatching A`) induced by a
coincidence `M` of `doubledCoreGraph A`, mapping each signal path to its matched partner. -/
noncomputable def coreCoincidenceToPerfectMatching (A : Type*)
    (M : (doubledCoreGraph A).Coincidence) : TauCeti.PerfectMatching A := by
  classical
  let partner : A → A := fun a ↦
    if a = (coreFeed M a).1.1 then (coreFeed M a).1.2 else (coreFeed M a).1.1
  have hinv : Function.Involutive partner := by
    intro a
    by_cases ha : a = (coreFeed M a).1.1
    · have hfeed := coreFeed_eq_coreFeed_of_inc M
        ((doubledCoreGraph_inc_iff A (coreFeed M a) _).mpr (Or.inr rfl))
      rw [show partner a = (coreFeed M a).1.2 from ite_eq_left ha]
      dsimp only [partner]
      rw [hfeed, ite_eq_right (coreFeed M a).2.symm]
      exact ha.symm
    · have ha2 : a = (coreFeed M a).1.2 :=
        (or_iff_right ha).mp ((doubledCoreGraph_inc_iff A (coreFeed M a) a).mp (inc_coreFeed M a))
      have hfeed := coreFeed_eq_coreFeed_of_inc M
        ((doubledCoreGraph_inc_iff A (coreFeed M a) _).mpr (Or.inl rfl))
      rw [show partner a = (coreFeed M a).1.1 from ite_eq_right ha]
      dsimp only [partner]
      rw [hfeed, ite_eq_left rfl]
      exact ha2.symm
  have hne : ∀ a : A, partner a ≠ a := by
    intro a
    dsimp only [partner]
    by_cases ha : a = (coreFeed M a).1.1
    · rw [ite_eq_left ha]
      exact fun heq ↦ (coreFeed M a).2 (ha.symm.trans heq.symm)
    · rw [ite_eq_right ha]
      exact Ne.symm ha
  exact TauCeti.PerfectMatching.ofInvolutive hinv hne

/-- When `|A|` is odd, `doubledCoreGraph A` admits no coincidences. -/
theorem isEmpty_coreCoincidence_of_odd (A : Type*) [Fintype A]
    (hodd : Odd (Fintype.card A)) : IsEmpty (doubledCoreGraph A).Coincidence :=
  ⟨fun M ↦ (TauCeti.isEmpty_perfectMatching_of_not_even (Nat.not_even_iff_odd.mpr hodd)).false
    (coreCoincidenceToPerfectMatching A M)⟩

end Papers.arxiv_2609_22564
