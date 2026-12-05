module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, "Very sharp distance and
   range transitions for random walk bridges on Ramanujan graphs", arXiv:2609.35213,
   https://arxiv.org/abs/2609.35213. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.35213/README.md.
-/

public import Papers.arxiv_2609_35213.Defs
public import Papers.arxiv_2609_35213.TreeGeneratingFunctions
public import Papers.arxiv_2609_35213.TreeReturns

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2609_35213.CoveringAndSpectral
import Papers.arxiv_2609_35213.HeightTransition
import Papers.arxiv_2609_35213.IntermediateReturns
import Papers.arxiv_2609_35213.SpectralApprox
import Papers.arxiv_2609_35213.TreeReturnAsymptotics

/-!
# First-Return Critical Window Estimate and End-Avoiding Decomposition

Formalization of Section 7 (`R-bridges.tex`, lines 879--970)
and `\label{eq:firstcritical}` (`\label{thm:critical}`, lines 239--245) from Itai Benjamini,
*Very sharp distance and range transitions for random walk bridges on Ramanujan graphs*
(`arXiv:2609.35213`), under standard Lean axioms.

## Main declarations

- `avoidingEndsProb`, `treeAvoidingEndsProb`, `avoidingEndsProb_eq`, `treeAvoidingEndsProb_eq`
- `avoidingEndsProb_sub_firstReturnProb_le`, `treeAvoidingEndsProb_sub_treeFirstReturnProb_le`
- `avoidingEndsProb_sub_treeAvoidingEndsProb_le`, `lemma_endcompare`, `lemma_firsterror`
- `tendsto_treeReturnProb_div_stationaryWeight_critical_ratio`,
  `firstReturnProb_critical_uniform`

-/

public section

open Filter Finset SimpleGraph
open scoped Topology

namespace Papers.arxiv_2609_35213

/-! ### 1. End-Avoiding Return Probabilities -/

section AvoidingEnds

/-- Probability $A_N(m, L)$ that a length-`m` walk on `G` at `o` returns at step `m`
without visiting `o` at times `1, ..., L` or `m - L, ..., m - 1` (scaled by `D ^ m`). -/
noncomputable def avoidingEndsProb {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V)
    (D m L : ℕ) : ℝ := by
  classical
  exact ((univ.filter fun w : WalkOfLength G o o m ↦
    (∀ r ∈ Icc 1 L, w.val.getVert r ≠ o) ∧ (∀ s ∈ Icc 1 L, w.val.getVert (m - s) ≠ o)).card :
      ℝ) / (D : ℝ) ^ m

/-- Definitional expansion of `avoidingEndsProb` under any decidability instance. -/
theorem avoidingEndsProb_def {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (D m L : ℕ)
    [DecidablePred fun w : WalkOfLength G o o m ↦
      (∀ r ∈ Icc 1 L, w.val.getVert r ≠ o) ∧ (∀ s ∈ Icc 1 L, w.val.getVert (m - s) ≠ o)] :
    avoidingEndsProb G o D m L =
      ((univ.filter fun w : WalkOfLength G o o m ↦
        (∀ r ∈ Icc 1 L, w.val.getVert r ≠ o) ∧
          (∀ s ∈ Icc 1 L, w.val.getVert (m - s) ≠ o)).card : ℝ) / (D : ℝ) ^ m := by
  unfold avoidingEndsProb; convert rfl

/-- Nonnegativity $0 \le A_N(m, L)$. -/
theorem avoidingEndsProb_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (D m L : ℕ) :
    0 ≤ avoidingEndsProb G o D m L := by classical rw [avoidingEndsProb_def]; positivity

/-- When $L = 0$ and $G$ is $D$-regular ($1 \le D$), $A_N(m, 0) = u_N(m)$. -/
@[simp, grind =]
theorem avoidingEndsProb_zero_left {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (m : ℕ) :
    avoidingEndsProb G o D m 0 = returnProb G o m := by
  classical
  rw [avoidingEndsProb_def, returnProb_eq_walkCount_div hreg hD, walkCount_def,
    filter_eq_self.mpr (fun _ _ ↦ by simp), card_univ]

/-- Upper bound $A_N(m, L) \le u_N(m)$ on any $D$-regular graph with $1 \le D$. -/
theorem avoidingEndsProb_le_returnProb {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (m L : ℕ) :
    avoidingEndsProb G o D m L ≤ returnProb G o m := by
  classical
  rw [avoidingEndsProb_def, returnProb_eq_walkCount_div hreg hD, walkCount_def]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_filter_le univ _) (by positivity)

/-- Lower bound $f_N(m) \le A_N(m, L)$ whenever $L < m$. -/
theorem firstReturnProb_le_avoidingEndsProb {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V)
    (D : ℕ) {m L : ℕ} (hLm : L < m) :
    firstReturnProb G o D m ≤ avoidingEndsProb G o D m L := by
  classical
  rw [firstReturnProb_def, avoidingEndsProb_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun w hw ↦ ?_)) (by positivity)
  have hfr := (isFirstReturn_def w.val).mp (mem_filter.mp hw).2; rw [w.length_val] at hfr
  exact mem_filter.mpr ⟨mem_univ _, fun r hr ↦ hfr.2 r (mem_Icc.mp hr).1
    ((mem_Icc.mp hr).2.trans_lt hLm), fun s hs ↦ have := mem_Icc.mp hs; hfr.2 (m - s) (by omega)
    (by omega)⟩

/-- Tree analog $A_{\mathbb{T}}(m, L)$: probability that a length-`m` walk on
`regularTreeGraph D` from `regularTreeRoot D` returns at step `m` avoiding times
`1, ..., L` and `m - L, ..., m - 1`. -/
noncomputable def treeAvoidingEndsProb (D m L : ℕ) : ℝ := by
  classical
  exact (((treeReturnWalks D m).filter fun p ↦
    (∀ r ∈ Icc 1 L, p.getVert r ≠ regularTreeRoot D) ∧
      (∀ s ∈ Icc 1 L, p.getVert (m - s) ≠ regularTreeRoot D)).card : ℝ) / (D : ℝ) ^ m

/-- Definitional expansion of `treeAvoidingEndsProb` under any decidability instance. -/
theorem treeAvoidingEndsProb_def (D m L : ℕ)
    [DecidablePred fun p : (regularTreeGraph D).Walk (regularTreeRoot D) (regularTreeRoot D) ↦
      (∀ r ∈ Icc 1 L, p.getVert r ≠ regularTreeRoot D) ∧
        (∀ s ∈ Icc 1 L, p.getVert (m - s) ≠ regularTreeRoot D)] :
    treeAvoidingEndsProb D m L =
      (((treeReturnWalks D m).filter fun p ↦
        (∀ r ∈ Icc 1 L, p.getVert r ≠ regularTreeRoot D) ∧
          (∀ s ∈ Icc 1 L, p.getVert (m - s) ≠ regularTreeRoot D)).card : ℝ) / (D : ℝ) ^ m := by
  unfold treeAvoidingEndsProb; convert rfl

/-- Nonnegativity $0 \le A_{\mathbb{T}}(m, L)$. -/
theorem treeAvoidingEndsProb_nonneg (D m L : ℕ) : 0 ≤ treeAvoidingEndsProb D m L := by
  classical rw [treeAvoidingEndsProb_def]; positivity

/-- When $L = 0$, $A_{\mathbb{T}}(m, 0) = t_m$. -/
@[simp, grind =]
theorem treeAvoidingEndsProb_zero_left (D m : ℕ) :
    treeAvoidingEndsProb D m 0 = treeReturnProb D m := by
  classical
  rw [treeAvoidingEndsProb_def, treeReturnProb_def, treeReturnCount_def,
    filter_eq_self.mpr (fun _ _ ↦ by simp)]

/-- Upper bound $A_{\mathbb{T}}(m, L) \le t_m$. -/
theorem treeAvoidingEndsProb_le_treeReturnProb (D m L : ℕ) :
    treeAvoidingEndsProb D m L ≤ treeReturnProb D m := by
  classical
  rw [treeAvoidingEndsProb_def, treeReturnProb_def, treeReturnCount_def]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (by positivity)

/-- Lower bound $f_{\mathbb{T}}(m) \le A_{\mathbb{T}}(m, L)$ whenever $L < m$. -/
theorem treeFirstReturnProb_le_treeAvoidingEndsProb (D : ℕ) {m L : ℕ} (hLm : L < m) :
    treeFirstReturnProb D m ≤ treeAvoidingEndsProb D m L := by
  classical
  rw [treeFirstReturnProb_def, treeFirstReturnCount_def, treeAvoidingEndsProb_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun p hp ↦ ?_)) (by positivity)
  rw [mem_treeFirstReturnWalks] at hp; exact mem_filter.mpr ⟨mem_treeReturnWalks.mpr hp.1,
    fun r hr ↦ hp.2.2 r (mem_Icc.mp hr).1 ((mem_Icc.mp hr).2.trans_lt hLm),
    fun s hs ↦ have := mem_Icc.mp hs; hp.2.2 (m - s) (by omega) (by omega)⟩

end AvoidingEnds

/-! ### 2. Combinatorial Inclusion-Exclusion (`\label{eq:endavoid}`) and Tail Bounds -/

section InclusionExclusionAndTail

private noncomputable def frWalkSet {V : Type*} {G : SimpleGraph V} (o : V)
    (S : ℕ → Finset (G.Walk o o)) (k : ℕ) : Finset (G.Walk o o) := by
  classical exact (S k).filter fun p ↦ 1 ≤ k ∧ ∀ j : ℕ, 1 ≤ j → j < k → p.getVert j ≠ o

private lemma mem_frWalkSet {V : Type*} {G : SimpleGraph V} {o : V}
    {S : ℕ → Finset (G.Walk o o)} {k : ℕ} {p : G.Walk o o} :
    p ∈ frWalkSet o S k ↔ p ∈ S k ∧ 1 ≤ k ∧ ∀ j : ℕ, 1 ≤ j → j < k → p.getVert j ≠ o := by
  classical unfold frWalkSet; rw [mem_filter]

private noncomputable def aeWalkSet {V : Type*} {G : SimpleGraph V} (o : V)
    (S : ℕ → Finset (G.Walk o o)) (m L : ℕ) : Finset (G.Walk o o) := by
  classical
  exact (S m).filter fun p ↦
    (∀ r ∈ Icc 1 L, p.getVert r ≠ o) ∧ (∀ s ∈ Icc 1 L, p.getVert (m - s) ≠ o)

private lemma mem_aeWalkSet {V : Type*} {G : SimpleGraph V} {o : V}
    {S : ℕ → Finset (G.Walk o o)} {m L : ℕ} {p : G.Walk o o} :
    p ∈ aeWalkSet o S m L ↔ p ∈ S m ∧
      (∀ r ∈ Icc 1 L, p.getVert r ≠ o) ∧ (∀ s ∈ Icc 1 L, p.getVert (m - s) ≠ o) := by
  classical unfold aeWalkSet; convert mem_filter

private lemma walk_append_getVert_le {V : Type*} {G : SimpleGraph V} {u x v : V}
    {p₁ : G.Walk u x} {p₂ : G.Walk x v} {a j : ℕ} (ha : p₁.length = a) (hj : j ≤ a) :
    (p₁.append p₂).getVert j = p₁.getVert j := by
  rw [Walk.getVert_append', ite_eq_left_iff.mpr fun h ↦ absurd hj (ha ▸ h)]

private lemma walk_append_getVert_add {V : Type*} {G : SimpleGraph V} {u x v : V}
    {p₁ : G.Walk u x} {p₂ : G.Walk x v} {a : ℕ} (ha : p₁.length = a) (j : ℕ) :
    (p₁.append p₂).getVert (a + j) = p₂.getVert j := by
  subst a; rcases eq_or_ne j 0 with rfl | hj0
  · rw [add_zero, walk_append_getVert_le rfl le_rfl, p₁.getVert_length, p₂.getVert_zero]
  · rw [Walk.getVert_append', ite_eq_right_iff.mpr fun h ↦ by omega, Nat.add_sub_cancel_left]

private lemma walk_take_append_drop {V : Type*} {G : SimpleGraph V} {o : V} {m r : ℕ}
    {p : G.Walk o o} (hp : p.length = m) (hr : r ≤ m) (hro : p.getVert r = o) :
    ((p.take r).copy rfl hro).append ((p.drop r).copy hro rfl) = p := by
  have h1 : ((p.take r).copy rfl hro).length = r := by simp [hp, Nat.min_eq_left hr]
  refine Walk.ext_getVert_le_length (by simp [hp]) fun k _ ↦ ?_
  by_cases hkr : k ≤ r
  · rw [walk_append_getVert_le h1 hkr]; simp [Walk.take_getVert, Nat.min_eq_right hkr]
  · rw [show k = r + (k - r) by omega, walk_append_getVert_add h1]; simp [Walk.drop_getVert]

private lemma walk_firstReturn_append_cancel {V : Type*} {G : SimpleGraph V} {o : V}
    {r₁ r₂ : ℕ} {p₁ q₁ p₂ q₂ : G.Walk o o} (hp₁ : p₁.length = r₁) (hq₁ : q₁.length = r₂)
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hp_av : ∀ j, 1 ≤ j → j < r₁ → p₁.getVert j ≠ o)
    (hq_av : ∀ j, 1 ≤ j → j < r₂ → q₁.getVert j ≠ o)
    (heq : p₁.append p₂ = q₁.append q₂) : r₁ = r₂ ∧ p₁ = q₁ ∧ p₂ = q₂ := by
  have hr_eq : r₁ = r₂ := by
    by_contra! hne; wlog hlt : r₁ < r₂ generalizing r₁ r₂ p₁ q₁ p₂ q₂
    · exact this hq₁ hp₁ hr₂ hr₁ hq_av hp_av heq.symm hne.symm (by omega)
    have hL : (p₁.append p₂).getVert r₁ = o := by simpa using walk_append_getVert_add hp₁ 0
    have hg := congrArg (·.getVert r₁) heq
    rw [walk_append_getVert_le hq₁ hlt.le, hL] at hg; exact hq_av r₁ hr₁ hlt hg.symm
  subst hr_eq
  refine ⟨rfl, Walk.ext_getVert_le_length (hp₁.trans hq₁.symm) fun j hj ↦ ?_,
    Walk.ext_getVert_le_length (by
      have h := congrArg Walk.length heq; simp [hp₁, hq₁] at h; omega) fun j _ ↦ ?_⟩
  · have hg := congrArg (·.getVert j) heq
    rwa [walk_append_getVert_le hp₁ (hp₁ ▸ hj), walk_append_getVert_le hq₁ (hp₁ ▸ hj)] at hg
  · have hg := congrArg (·.getVert (r₁ + j)) heq
    rwa [walk_append_getVert_add hp₁ j, walk_append_getVert_add hq₁ j] at hg

private lemma walk_first_visit_split {V : Type*} {G : SimpleGraph V} {o : V} {m L : ℕ}
    {p : G.Walk o o} (hp : p.length = m) (hLm : L ≤ m) (hex : ∃ r ∈ Icc 1 L, p.getVert r = o) :
    ∃ r ∈ Icc 1 L, ∃ p₁ p₂ : G.Walk o o, p₁.length = r ∧
      (∀ j, 1 ≤ j → j < r → p₁.getVert j ≠ o) ∧ p₂.length = m - r ∧ p₁.append p₂ = p := by
  classical
  have hex' : ∃ r : ℕ, 1 ≤ r ∧ r ≤ L ∧ p.getVert r = o := by
    simpa only [mem_Icc, and_assoc] using hex
  let r := Nat.find hex'; have hr := Nat.find_spec hex'; have hrm : r ≤ m := hr.2.1.trans hLm
  exact ⟨r, mem_Icc.mpr ⟨hr.1, hr.2.1⟩, (p.take r).copy rfl hr.2.2, (p.drop r).copy hr.2.2 rfl,
    by simp [hp, Nat.min_eq_left hrm], fun j hj1 hjr hjeq ↦ Nat.find_min hex' hjr ⟨hj1,
      hjr.le.trans hr.2.1, by simpa [Walk.take_getVert, Nat.min_eq_right hjr.le] using hjeq⟩,
    by simp [hp], walk_take_append_drop hp hrm hr.2.2⟩

private lemma card_filter_end_reverse_eq {V : Type*} {G : SimpleGraph V} (o : V)
    (S : ℕ → Finset (G.Walk o o)) (hS : ∀ k p, p ∈ S k ↔ p.length = k) {m L : ℕ} (hLm : L ≤ m)
    [DecidablePred fun p : G.Walk o o ↦ ∃ s ∈ Icc 1 L, p.getVert (m - s) = o]
    [DecidablePred fun p : G.Walk o o ↦ ∃ r ∈ Icc 1 L, p.getVert r = o] :
    ((S m).filter fun p : G.Walk o o ↦ ∃ s ∈ Icc 1 L, p.getVert (m - s) = o).card =
      ((S m).filter fun p : G.Walk o o ↦ ∃ r ∈ Icc 1 L, p.getVert r = o).card :=
  card_bij (fun p _ ↦ p.reverse) (fun p hp ↦ by
    obtain ⟨hp1, s, hs, hseq⟩ := mem_filter.mp hp; have hpl := (hS m p).mp hp1
    exact mem_filter.mpr ⟨(hS m _).mpr (by simp [hpl]), s, hs,
      by rwa [Walk.getVert_reverse, hpl]⟩)
    (fun _ _ _ _ h ↦ Walk.reverse_injective h) fun q hq ↦ by
      obtain ⟨hq1, r, hr, hreq⟩ := mem_filter.mp hq; have hql := (hS m q).mp hq1
      exact ⟨q.reverse, mem_filter.mpr ⟨(hS m _).mpr (by simp [hql]), r, hr, by
        rw [Walk.getVert_reverse, hql, Nat.sub_sub_self ((mem_Icc.mp hr).2.trans hLm), hreq]⟩,
        q.reverse_reverse⟩

private lemma card_filter_exists_first_and_eq {V : Type*} {G : SimpleGraph V} (o : V)
    (S : ℕ → Finset (G.Walk o o)) (hS : ∀ k p, p ∈ S k ↔ p.length = k) {m L : ℕ} (hLm : L < m)
    (Q : ℕ → G.Walk o o → Prop)
    (hQ : ∀ r ∈ Icc 1 L, ∀ p₁ p₂ : G.Walk o o,
      p₁.length = r → (Q m (p₁.append p₂) ↔ Q (m - r) p₂))
    [DecidablePred fun p : G.Walk o o ↦ (∃ r ∈ Icc 1 L, p.getVert r = o) ∧ Q m p]
    [∀ r, DecidablePred fun p : G.Walk o o ↦ Q (m - r) p] :
    ((S m).filter fun p : G.Walk o o ↦ (∃ r ∈ Icc 1 L, p.getVert r = o) ∧ Q m p).card =
      ∑ r ∈ Icc 1 L, (frWalkSet o S r).card * ((S (m - r)).filter (Q (m - r))).card := by
  classical
  simp_rw [← card_product]; rw [← card_sigma]; symm
  refine card_bij (fun ⟨_, p₁, p₂⟩ _ ↦ p₁.append p₂) (fun ⟨r, p₁, p₂⟩ hm ↦ ?_)
    (fun ⟨r₁, p₁, p₂⟩ hm₁ ⟨r₂, q₁, q₂⟩ hm₂ heq ↦ ?_) fun p hp ↦ ?_
  · simp only [mem_sigma, mem_product, mem_frWalkSet, mem_filter] at hm ⊢
    rcases hm with ⟨hr, ⟨hp₁, _, _⟩, hp₂, hq₂⟩
    have hl := (hS r p₁).mp hp₁; have := (mem_Icc.mp hr).2
    exact ⟨(hS m _).mpr (by rw [Walk.length_append, hl, (hS _ p₂).mp hp₂]; omega),
      ⟨r, hr, by simpa using walk_append_getVert_add (p₂ := p₂) hl 0⟩, (hQ r hr p₁ p₂ hl).mpr hq₂⟩
  · simp only [mem_sigma, mem_product, mem_frWalkSet] at hm₁ hm₂
    rcases hm₁ with ⟨_, ⟨hp₁, hr₁, hp_av⟩, _⟩; rcases hm₂ with ⟨_, ⟨hq₁, hr₂, hq_av⟩, _⟩
    obtain ⟨rfl, rfl, rfl⟩ := walk_firstReturn_append_cancel
      ((hS r₁ p₁).mp hp₁) ((hS r₂ q₁).mp hq₁) hr₁ hr₂ hp_av hq_av heq; rfl
  · rw [mem_filter, hS m] at hp
    obtain ⟨r, hr, p₁, p₂, hl₁, hav₁, hl₂, hpeq⟩ := walk_first_visit_split hp.1 hLm.le hp.2.1
    refine ⟨⟨r, p₁, p₂⟩, ?_, hpeq⟩
    simp only [mem_sigma, mem_product, mem_frWalkSet, mem_filter, hS r, hS (m - r)]
    exact ⟨hr, ⟨hl₁, (mem_Icc.mp hr).1, hav₁⟩, hl₂, (hQ r hr p₁ p₂ hl₁).mp (hpeq ▸ hp.2.2)⟩

private lemma card_filter_exists_first_eq {V : Type*} {G : SimpleGraph V} (o : V)
    (S : ℕ → Finset (G.Walk o o)) (hS : ∀ k p, p ∈ S k ↔ p.length = k) {m L : ℕ} (hLm : L < m)
    [DecidablePred fun p : G.Walk o o ↦ ∃ r ∈ Icc 1 L, p.getVert r = o] :
    ((S m).filter fun p : G.Walk o o ↦ ∃ r ∈ Icc 1 L, p.getVert r = o).card =
      ∑ r ∈ Icc 1 L, (frWalkSet o S r).card * (S (m - r)).card := by
  classical
  convert card_filter_exists_first_and_eq o S hS hLm (fun _ _ ↦ True)
    (fun _ _ _ _ _ ↦ Iff.rfl) using 2 <;> simp

private lemma card_filter_exists_both_eq {V : Type*} {G : SimpleGraph V} (o : V)
    (S : ℕ → Finset (G.Walk o o)) (hS : ∀ k p, p ∈ S k ↔ p.length = k) {m L : ℕ} (hLm : 2 * L < m)
    [DecidablePred fun p : G.Walk o o ↦
      (∃ r ∈ Icc 1 L, p.getVert r = o) ∧ (∃ s ∈ Icc 1 L, p.getVert (m - s) = o)] :
    ((S m).filter fun p : G.Walk o o ↦
        (∃ r ∈ Icc 1 L, p.getVert r = o) ∧ (∃ s ∈ Icc 1 L, p.getVert (m - s) = o)).card =
      ∑ r ∈ Icc 1 L, ∑ s ∈ Icc 1 L,
        (frWalkSet o S r).card * (frWalkSet o S s).card * (S (m - r - s)).card := by
  classical
  rw [card_filter_exists_first_and_eq o S hS (by omega : L < m)
    (fun k p ↦ ∃ s ∈ Icc 1 L, p.getVert (k - s) = o) fun r hr _ p₂ hp₁ ↦
      exists_congr fun s ↦ and_congr_right fun hs ↦ by
        have := (mem_Icc.mp hr).2; have := (mem_Icc.mp hs).2
        rw [show m - s = r + (m - r - s) by omega, walk_append_getVert_add hp₁]]
  refine sum_congr rfl fun r hr ↦ ?_; have := (mem_Icc.mp hr).2
  rw [card_filter_end_reverse_eq o S hS (by omega : L ≤ m - r),
    card_filter_exists_first_eq o S hS (by omega : L < m - r), mul_sum]
  exact sum_congr rfl fun s _ ↦ by ring

private noncomputable def closedWalkSet {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V)
    (k : ℕ) : Finset (G.Walk o o) := by
  classical exact univ.image (WalkOfLength.val : WalkOfLength G o o k → G.Walk o o)

private lemma mem_closedWalkSet {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (k : ℕ)
    (p : G.Walk o o) : p ∈ closedWalkSet G o k ↔ p.length = k := by
  classical
  exact mem_image.trans
    ⟨fun ⟨w, _, hw⟩ ↦ hw ▸ w.length_val, fun hp ↦ ⟨WalkOfLength.mk p hp, mem_univ _, rfl⟩⟩

private lemma card_closedWalkSet {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (k : ℕ) :
    (closedWalkSet G o k).card = walkCount G o o k := by
  classical
  rw [closedWalkSet, card_image_of_injective _ (fun _ _ h ↦ WalkOfLength.ext h),
    card_univ, walkCount_def]

private lemma card_frWalkSet_closedWalkSet {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V)
    (k : ℕ) [DecidablePred fun w : WalkOfLength G o o k ↦ isFirstReturn w.val] :
    (frWalkSet o (closedWalkSet G o) k).card =
      (univ.filter fun w : WalkOfLength G o o k ↦ isFirstReturn w.val).card := by
  classical
  symm; refine card_bij (fun w _ ↦ w.val) (fun w hw ↦ ?_)
    (fun _ _ _ _ h ↦ WalkOfLength.ext h) fun p hp ↦ ?_
  · obtain ⟨hk, hav⟩ := (isFirstReturn_def w.val).mp (mem_filter.mp hw).2
    rw [w.length_val] at hk hav
    exact mem_frWalkSet.mpr ⟨(mem_closedWalkSet G o k _).mpr w.length_val, hk, hav⟩
  · obtain ⟨hp1, hk, hav⟩ := mem_frWalkSet.mp hp
    have hl := (mem_closedWalkSet G o k p).mp hp1; rw [← hl] at hk hav
    exact ⟨⟨p, hl⟩, mem_filter.mpr ⟨mem_univ _, (isFirstReturn_def p).mpr ⟨hk, hav⟩⟩, rfl⟩

private lemma card_aeWalkSet_closedWalkSet {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V)
    (m L : ℕ) [DecidablePred fun w : WalkOfLength G o o m ↦
      (∀ r ∈ Icc 1 L, w.val.getVert r ≠ o) ∧ (∀ s ∈ Icc 1 L, w.val.getVert (m - s) ≠ o)] :
    (aeWalkSet o (closedWalkSet G o) m L).card =
      (univ.filter fun w : WalkOfLength G o o m ↦ (∀ r ∈ Icc 1 L, w.val.getVert r ≠ o) ∧
        (∀ s ∈ Icc 1 L, w.val.getVert (m - s) ≠ o)).card := by
  classical
  symm; refine card_bij (fun w _ ↦ w.val) (fun w hw ↦ ?_)
    (fun _ _ _ _ h ↦ WalkOfLength.ext h) fun p hp ↦ ?_
  · exact mem_aeWalkSet.mpr ⟨(mem_closedWalkSet G o m _).mpr w.length_val, (mem_filter.mp hw).2⟩
  · obtain ⟨hp1, h1, h2⟩ := mem_aeWalkSet.mp hp
    exact ⟨⟨p, (mem_closedWalkSet G o m p).mp hp1⟩, mem_filter.mpr ⟨mem_univ _, h1, h2⟩, rfl⟩

private lemma frWalkSet_treeReturnWalks (D r : ℕ) :
    frWalkSet (regularTreeRoot D) (treeReturnWalks D) r = treeFirstReturnWalks D r := by
  ext p; rw [mem_frWalkSet, mem_treeFirstReturnWalks, mem_treeReturnWalks]; tauto

private lemma treeAvoidingEndsProb_eq_div_card_aeWalkSet (D m L : ℕ) :
    treeAvoidingEndsProb D m L =
      ((aeWalkSet (regularTreeRoot D) (treeReturnWalks D) m L).card : ℝ) / (D : ℝ) ^ m := by
  classical rw [treeAvoidingEndsProb_def]; congr 3; ext p; simp only [mem_filter, mem_aeWalkSet]

private lemma sum_Icc_mul_div_pow (D m : ℕ) (s : Finset ℕ) (hs : ∀ r ∈ s, r ≤ m) (a b : ℕ → ℝ) :
    (∑ r ∈ s, a r * b (m - r)) / (D : ℝ) ^ m =
      ∑ r ∈ s, (a r / (D : ℝ) ^ r) * (b (m - r) / (D : ℝ) ^ (m - r)) := by
  rw [sum_div]; refine sum_congr rfl fun r hr ↦ ?_
  rw [show (D : ℝ) ^ m = (D : ℝ) ^ r * (D : ℝ) ^ (m - r) by
    rw [← pow_add, Nat.add_sub_of_le (hs r hr)], ← div_mul_div_comm]

private lemma aeWalkSet_div_pow_eq {V : Type*} {G : SimpleGraph V} (o : V)
    (S : ℕ → Finset (G.Walk o o)) (hS : ∀ k p, p ∈ S k ↔ p.length = k)
    (D : ℕ) {m L : ℕ} (hLm : 2 * L < m) (u f : ℕ → ℝ)
    (hu : ∀ k, ((S k).card : ℝ) / (D : ℝ) ^ k = u k)
    (hf : ∀ r ∈ Icc 1 L, ((frWalkSet o S r).card : ℝ) / (D : ℝ) ^ r = f r) :
    ((aeWalkSet o S m L).card : ℝ) / (D : ℝ) ^ m = u m -
      2 * ∑ r ∈ Icc 1 L, f r * u (m - r) +
      ∑ r ∈ Icc 1 L, ∑ s ∈ Icc 1 L, f r * f s * u (m - r - s) := by
  classical
  let E₁ : G.Walk o o → Prop := fun p ↦ ∃ r ∈ Icc 1 L, p.getVert r = o
  let E₂ : G.Walk o o → Prop := fun p ↦ ∃ s ∈ Icc 1 L, p.getVert (m - s) = o
  have hie : ((aeWalkSet o S m L).card : ℝ) = ((S m).card : ℝ) -
      (((S m).filter E₁).card : ℝ) - (((S m).filter E₂).card : ℝ) +
      (((S m).filter fun p ↦ E₁ p ∧ E₂ p).card : ℝ) := by
    rw [show aeWalkSet o S m L = (S m).filter fun p ↦ ¬ E₁ p ∧ ¬ E₂ p by
        ext p; rw [mem_aeWalkSet, mem_filter]; aesop,
      show ((S m).card : ℝ) = ∑ _p ∈ S m, (1 : ℝ) by simp]
    simp only [card_filter, Nat.cast_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    by_cases h1 : E₁ p <;> by_cases h2 : E₂ p <;>
      · dsimp only [E₁, E₂] at h1 h2; simp only [mem_Icc] at h1 h2; simp [E₁, E₂, h1, h2]
  rw [hie, card_filter_end_reverse_eq o S hS (by omega : L ≤ m),
    card_filter_exists_first_eq o S hS (by omega : L < m),
    card_filter_exists_both_eq o S hS hLm, sub_sub, ← two_mul]; push_cast
  rw [add_div, sub_div, mul_div_assoc,
    sum_Icc_mul_div_pow D m (Icc 1 L) (fun r hr ↦ by have := (mem_Icc.mp hr).2; omega)
      (fun r ↦ ((frWalkSet o S r).card : ℝ)) (fun k ↦ ((S k).card : ℝ)), hu]
  simp_rw [sum_div, hu]
  rw [sum_congr rfl fun r hr ↦ by rw [hf r hr],
    sum_congr rfl fun r hr ↦ sum_congr rfl fun s hs ↦ ?_]
  have := (mem_Icc.mp hr).2; have := (mem_Icc.mp hs).2
  rw [show (D : ℝ) ^ m = (D : ℝ) ^ r * (D : ℝ) ^ s * (D : ℝ) ^ (m - r - s) by
      rw [← pow_add, ← pow_add, show r + s + (m - r - s) = m by omega],
    ← div_mul_div_comm, ← div_mul_div_comm, hf r hr, hf s hs, hu]

private lemma aeWalkSet_sub_frWalkSet_div_pow_le {V : Type*} {G : SimpleGraph V} (o : V)
    (S : ℕ → Finset (G.Walk o o)) (hS : ∀ k p, p ∈ S k ↔ p.length = k)
    (D : ℕ) {m L : ℕ} (hLm : 2 * L < m) (u : ℕ → ℝ)
    (hu : ∀ k, ((S k).card : ℝ) / (D : ℝ) ^ k = u k) :
    ((aeWalkSet o S m L).card : ℝ) / (D : ℝ) ^ m - ((frWalkSet o S m).card : ℝ) / (D : ℝ) ^ m ≤
      ∑ r ∈ Icc (L + 1) (m - L - 1), u r * u (m - r) := by
  classical
  have hsub : frWalkSet o S m ⊆ aeWalkSet o S m L := fun p hp ↦ by
    rw [mem_frWalkSet, hS m] at hp; rw [mem_aeWalkSet, hS m]
    exact ⟨hp.1, fun r hr ↦ hp.2.2 r (mem_Icc.mp hr).1 (by have := (mem_Icc.mp hr).2; omega),
      fun s hs ↦ have := mem_Icc.mp hs; hp.2.2 (m - s) (by omega) (by omega)⟩
  have hsdiff : aeWalkSet o S m L \ frWalkSet o S m ⊆ (Icc (L + 1) (m - L - 1)).biUnion
      fun r ↦ (S m).filter fun p : G.Walk o o ↦ p.getVert r = o := fun p hp ↦ by
    rw [Finset.mem_sdiff, mem_aeWalkSet, mem_frWalkSet] at hp; rcases hp with ⟨⟨hm, h1, h2⟩, hnot⟩
    obtain ⟨r, hr1, hrm, hreq⟩ : ∃ r : ℕ, 1 ≤ r ∧ r < m ∧ p.getVert r = o := by
      by_contra! h; exact hnot ⟨hm, by omega, h⟩
    refine mem_biUnion.mpr ⟨r, mem_Icc.mpr ⟨?_, ?_⟩, mem_filter.mpr ⟨hm, hreq⟩⟩
    · by_contra! h; exact h1 r (mem_Icc.mpr ⟨hr1, by omega⟩) hreq
    · by_contra! h; exact h2 (m - r) (mem_Icc.mpr ⟨by omega, by omega⟩)
        (by rwa [show m - (m - r) = r by omega])
  have hsplit_r : ∀ r ∈ Icc (L + 1) (m - L - 1), ((S m).filter
      fun p : G.Walk o o ↦ p.getVert r = o).card ≤ (S r).card * (S (m - r)).card := fun r hr ↦ by
    have hrm : r ≤ m := by have := (mem_Icc.mp hr).2; omega
    refine (card_le_card (t := (S r ×ˢ S (m - r)).image fun q ↦ q.1.append q.2)
      fun p hp ↦ ?_).trans (card_image_le.trans (card_product _ _).le)
    obtain ⟨hpm, hro⟩ := mem_filter.mp hp; have hl := (hS m p).mp hpm
    exact mem_image.mpr ⟨((p.take r).copy rfl hro, (p.drop r).copy hro rfl),
      mem_product.mpr ⟨(hS r _).mpr (by simp [hl, Nat.min_eq_left hrm]),
        (hS (m - r) _).mpr (by simp [hl])⟩, walk_take_append_drop hl hrm hro⟩
  have h1 : ((aeWalkSet o S m L \ frWalkSet o S m).card : ℝ) + ((frWalkSet o S m).card : ℝ) =
      ((aeWalkSet o S m L).card : ℝ) := by exact_mod_cast card_sdiff_add_card_eq_card hsub
  have h2 : ((aeWalkSet o S m L \ frWalkSet o S m).card : ℝ) ≤
      ∑ r ∈ Icc (L + 1) (m - L - 1), ((S r).card : ℝ) * ((S (m - r)).card : ℝ) := by
    exact_mod_cast (card_le_card hsdiff).trans (card_biUnion_le.trans (sum_le_sum hsplit_r))
  rw [← sub_div]; refine (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans_eq ?_
  rw [sum_Icc_mul_div_pow D m (Icc (L + 1) (m - L - 1))
    (fun r hr ↦ by have := (mem_Icc.mp hr).2; omega)
    (fun r ↦ ((S r).card : ℝ)) (fun k ↦ ((S k).card : ℝ))]
  simp_rw [hu]

/-- Exact inclusion-exclusion identity `\label{eq:endavoid}` on finite $D$-regular graphs below
the girth: for $1 \le D$, $2 L < m$, $L < G.\mathrm{girth}$, and $\neg G.\mathrm{IsAcyclic}$,
$A_N(m, L) = u_N(m) - 2 \sum_{r = 1}^L f_{\mathbb{T}}(r) u_N(m - r) +
\sum_{r, s = 1}^L f_{\mathbb{T}}(r) f_{\mathbb{T}}(s) u_N(m - r - s)$. -/
theorem avoidingEndsProb_eq {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (hacyc : ¬ G.IsAcyclic)
    {m L : ℕ} (hLm : 2 * L < m) (hLg : L < G.girth) :
    avoidingEndsProb G o D m L = returnProb G o m -
      2 * ∑ r ∈ Icc 1 L, treeFirstReturnProb D r * returnProb G o (m - r) +
      ∑ r ∈ Icc 1 L, ∑ s ∈ Icc 1 L,
        treeFirstReturnProb D r * treeFirstReturnProb D s * returnProb G o (m - r - s) := by
  classical
  rw [avoidingEndsProb_def, ← card_aeWalkSet_closedWalkSet G o m L]
  exact aeWalkSet_div_pow_eq o (closedWalkSet G o) (mem_closedWalkSet G o) D hLm
    (returnProb G o) (treeFirstReturnProb D)
    (fun k ↦ by rw [card_closedWalkSet, returnProb_eq_walkCount_div hreg hD o k]) fun r hr ↦ by
      rw [card_frWalkSet_closedWalkSet, ← firstReturnProb_def,
        firstReturnProb_eq_treeFirstReturnProb_of_lt_girth hreg hD o hacyc
          ((mem_Icc.mp hr).2.trans_lt hLg)]

/-- Exact inclusion-exclusion identity `\label{eq:endavoid}` on $\mathbb{T}_D$: for $2 L < m$,
$A_{\mathbb{T}}(m, L) = t_m - 2 \sum_{r = 1}^L f_{\mathbb{T}}(r) t_{m - r} +
\sum_{r, s = 1}^L f_{\mathbb{T}}(r) f_{\mathbb{T}}(s) t_{m - r - s}$. -/
theorem treeAvoidingEndsProb_eq (D : ℕ) {m L : ℕ} (hLm : 2 * L < m) :
    treeAvoidingEndsProb D m L = treeReturnProb D m -
      2 * ∑ r ∈ Icc 1 L, treeFirstReturnProb D r * treeReturnProb D (m - r) +
      ∑ r ∈ Icc 1 L, ∑ s ∈ Icc 1 L,
        treeFirstReturnProb D r * treeFirstReturnProb D s * treeReturnProb D (m - r - s) := by
  classical
  rw [treeAvoidingEndsProb_eq_div_card_aeWalkSet]
  exact aeWalkSet_div_pow_eq (regularTreeRoot D) (treeReturnWalks D)
    (fun _ _ ↦ mem_treeReturnWalks) D hLm (treeReturnProb D) (treeFirstReturnProb D)
    (fun k ↦ by rw [← treeReturnCount_def, treeReturnProb_def]) fun r _ ↦ by
      rw [frWalkSet_treeReturnWalks, ← treeFirstReturnCount_def, treeFirstReturnProb_def]

/-- Nonnegativity $0 \le A_N(m, L) - f_N(m)$ for $L < m$. -/
theorem avoidingEndsProb_sub_firstReturnProb_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (o : V) (D : ℕ) {m L : ℕ} (hLm : L < m) :
    0 ≤ avoidingEndsProb G o D m L - firstReturnProb G o D m :=
  sub_nonneg.mpr (firstReturnProb_le_avoidingEndsProb G o D hLm)

/-- Intermediate-return upper bound (`R-bridges.tex`, lines 918--924): for $D$-regular $G$
($1 \le D$) and $2 L < m$,
$A_N(m, L) - f_N(m) \le \sum_{r = L + 1}^{m - L - 1} u_N(r) u_N(m - r)$. -/
theorem avoidingEndsProb_sub_firstReturnProb_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V)
    {m L : ℕ} (hLm : 2 * L < m) :
    avoidingEndsProb G o D m L - firstReturnProb G o D m ≤
      ∑ r ∈ Icc (L + 1) (m - L - 1), returnProb G o r * returnProb G o (m - r) := by
  classical
  rw [avoidingEndsProb_def, firstReturnProb_def, ← card_aeWalkSet_closedWalkSet G o m L,
    ← card_frWalkSet_closedWalkSet G o m]
  exact aeWalkSet_sub_frWalkSet_div_pow_le o (closedWalkSet G o) (mem_closedWalkSet G o) D hLm _
    fun k ↦ by rw [card_closedWalkSet, returnProb_eq_walkCount_div hreg hD o k]

/-- Nonnegativity $0 \le A_{\mathbb{T}}(m, L) - f_{\mathbb{T}}(m)$ for $L < m$. -/
theorem treeAvoidingEndsProb_sub_treeFirstReturnProb_nonneg (D : ℕ) {m L : ℕ} (hLm : L < m) :
    0 ≤ treeAvoidingEndsProb D m L - treeFirstReturnProb D m :=
  sub_nonneg.mpr (treeFirstReturnProb_le_treeAvoidingEndsProb D hLm)

/-- Tree intermediate-return bound (`R-bridges.tex`, lines 925--929): for $3 \le D$, there is
$C > 0$ depending only on $D$ such that for all even $m$ and $1 \le L < m / 2$,
$0 \le A_{\mathbb{T}}(m, L) - f_{\mathbb{T}}(m) \le C t_m L^{-1/2}$. -/
theorem treeAvoidingEndsProb_sub_treeFirstReturnProb_le {D : ℕ} (hD : 3 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ m L : ℕ, Even m → 1 ≤ L → 2 * L < m →
      0 ≤ treeAvoidingEndsProb D m L - treeFirstReturnProb D m ∧
        treeAvoidingEndsProb D m L - treeFirstReturnProb D m ≤
          C * treeReturnProb D m * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨CT, hCT_pos, hCT_bd⟩ := treeReturnProb_le_mul_treeScale hD
  obtain ⟨cD, _, hcD_pos, _, hcD_bd⟩ := exists_treeReturnProb_even_bounds hD
  refine ⟨CT ^ 2 * (4 * 2 ^ ((3 : ℝ) / 2)) / cD, by positivity, fun m L hm_even hL1 hLm ↦
    ⟨treeAvoidingEndsProb_sub_treeFirstReturnProb_nonneg D (by omega), ?_⟩⟩
  classical
  have hraw : treeAvoidingEndsProb D m L - treeFirstReturnProb D m ≤
      CT ^ 2 * ∑ r ∈ Icc L (m - L), treeScale D r * treeScale D (m - r) := by
    rw [treeAvoidingEndsProb_eq_div_card_aeWalkSet, treeFirstReturnProb_def,
      treeFirstReturnCount_def, ← frWalkSet_treeReturnWalks, mul_sum]
    refine ((aeWalkSet_sub_frWalkSet_div_pow_le _ _ (fun _ _ ↦ mem_treeReturnWalks) D hLm _
      fun k ↦ by rw [← treeReturnCount_def, treeReturnProb_def]).trans
      (sum_le_sum_of_subset_of_nonneg (fun r hr ↦ by rw [mem_Icc] at hr ⊢; omega) fun r _ _ ↦
        mul_nonneg (treeReturnProb_nonneg D r) (treeReturnProb_nonneg D (m - r)))).trans
      (sum_le_sum fun r _ ↦ ?_)
    linarith [mul_le_mul (hCT_bd r) (hCT_bd (m - r)) (treeReturnProb_nonneg D (m - r))
      (mul_nonneg hCT_pos.le (treeScale_nonneg hD r))]
  refine (hraw.trans (mul_le_mul_of_nonneg_left (sum_treeScale_mul_le hD m L hL1 (by omega))
    (sq_nonneg CT))).trans ?_
  rw [show (CT ^ 2 * (4 * 2 ^ ((3 : ℝ) / 2)) / cD) * treeReturnProb D m *
      (L : ℝ) ^ (-(1 / 2 : ℝ)) = CT ^ 2 * (4 * 2 ^ ((3 : ℝ) / 2) *
      (treeReturnProb D m / cD) * (L : ℝ) ^ (-(1 / 2 : ℝ))) by ring]
  gcongr; exact (le_div_iff₀ hcD_pos).mpr
    (by rw [mul_comm]; simpa [treeScale_def] using (hcD_bd m hm_even).1)

end InclusionExclusionAndTail

/-! ### 3. End-Avoiding Comparison (`\label{eq:endcompare}`) and `\label{eq:firsterror}` -/

section ComparisonAndError

/-- Deterministic comparison (`R-bridges.tex`, lines 909--916): if
$|u_N(k) - s_N - t_k| \le \varepsilon_0 \rho^k$ for all even $1 \le k \le m$, then
$|A_N(m, L) - A_{\mathbb{T}}(m, L) - s_N \beta_L^2| \le 4 \varepsilon_0 \rho^m$. -/
theorem avoidingEndsProb_sub_treeAvoidingEndsProb_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 3 ≤ D) (o : V)
    (hacyc : ¬ G.IsAcyclic) {m L : ℕ} (hm_even : Even m) (hLm : 2 * L < m) (hLg : L < G.girth)
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (happrox : ∀ k : ℕ, 1 ≤ k → k ≤ m → Even k →
      |returnProb G o k - stationaryWeight G - treeReturnProb D k| ≤ ε₀ * rho D ^ k) :
    |avoidingEndsProb G o D m L - treeAvoidingEndsProb D m L -
        stationaryWeight G * truncatedBeta D L ^ 2| ≤ 4 * ε₀ * rho D ^ m := by
  have hρ_pos : 0 < rho D := rho_pos hD
  let δ : ℕ → ℝ := fun k ↦ returnProb G o k - stationaryWeight G - treeReturnProb D k
  let S₁ := ∑ r ∈ Icc 1 L, treeFirstReturnProb D r * δ (m - r)
  let S₂ := ∑ r ∈ Icc 1 L, ∑ s' ∈ Icc 1 L,
    treeFirstReturnProb D r * treeFirstReturnProb D s' * δ (m - r - s')
  have hdiff : avoidingEndsProb G o D m L - treeAvoidingEndsProb D m L -
      stationaryWeight G * truncatedBeta D L ^ 2 = δ m - 2 * S₁ + S₂ := by
    rw [avoidingEndsProb_eq hreg (by omega) o hacyc hLm hLg, treeAvoidingEndsProb_eq D hLm,
      truncatedBeta_def]
    simp_rw [show ∀ k, returnProb G o k = stationaryWeight G + treeReturnProb D k + δ k from
      fun k ↦ by dsimp [δ]; ring, mul_add, sum_add_distrib, ← sum_mul, ← sum_mul_sum]
    dsimp only [S₁, S₂]; ring
  have hδ_k : ∀ k : ℕ, k < m → Even k → |δ (m - k)| ≤ ε₀ * rho D ^ m * (rho D)⁻¹ ^ k := by
    rintro k hkm ⟨b, _⟩; obtain ⟨a, _⟩ := hm_even
    have hbd := happrox (m - k) (by omega) (by omega) ⟨a - b, by omega⟩
    rwa [show rho D ^ (m - k) = rho D ^ m * (rho D)⁻¹ ^ k by
      rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero k hρ_pos.ne'), ← pow_add,
        Nat.sub_add_cancel hkm.le], ← mul_assoc] at hbd
  let T : ℕ → ℝ := fun r ↦ treeFirstReturnProb D r * (rho D)⁻¹ ^ r
  let S : ℝ := ∑ r ∈ Icc 1 L, T r
  have hS_nn : 0 ≤ S := sum_nonneg fun r _ ↦
    mul_nonneg (treeFirstReturnProb_nonneg D r) (pow_nonneg (inv_nonneg.mpr hρ_pos.le) r)
  have hS_le : S ≤ 1 := by
    have hα := alpha_le_truncatedAlpha hD L; rw [truncatedAlpha_def] at hα; linarith [alpha_pos hD]
  have hsum1 : |S₁| ≤ ε₀ * rho D ^ m * S := by
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun r hr ↦ ?_).trans_eq (by rw [← mul_sum]))
    rcases Nat.even_or_odd r with hr_ev | hr_odd
    · rw [abs_mul, abs_of_nonneg (treeFirstReturnProb_nonneg D r)]
      exact (mul_le_mul_of_nonneg_left (hδ_k r (by have := (mem_Icc.mp hr).2; omega) hr_ev)
        (treeFirstReturnProb_nonneg D r)).trans_eq (by dsimp [T]; ring)
    · simp [T, treeFirstReturnProb_odd hr_odd]
  have hsum2 : |S₂| ≤ ε₀ * rho D ^ m * (S * S) := by
    refine (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun _ _ ↦ abs_sum_le_sum_abs _ _).trans
      <| (sum_le_sum (g := fun r ↦ ∑ s' ∈ Icc 1 L, ε₀ * rho D ^ m * (T r * T s')) fun r hr ↦
        sum_le_sum (g := fun s' ↦ ε₀ * rho D ^ m * (T r * T s')) fun s' hs' ↦ ?_).trans_eq
        (by simp_rw [← mul_sum, ← sum_mul]; rfl)
    rw [mem_Icc] at hr hs'
    rcases Nat.even_or_odd r with hr_ev | hr_odd <;>
      rcases Nat.even_or_odd s' with hs_ev | hs_odd
    · have hbd := hδ_k (r + s') (by omega) (hr_ev.add hs_ev)
      have hnn := mul_nonneg (treeFirstReturnProb_nonneg D r) (treeFirstReturnProb_nonneg D s')
      rw [show m - (r + s') = m - r - s' by omega, pow_add] at hbd
      dsimp only; rw [abs_mul, abs_of_nonneg hnn]
      exact (mul_le_mul_of_nonneg_left hbd hnn).trans_eq (by dsimp [T]; ring)
    all_goals simp [T, treeFirstReturnProb_odd, *]
  have htri := (abs_add_le (δ m - 2 * S₁) S₂).trans (add_le_add (abs_sub (δ m) (2 * S₁)) le_rfl)
  rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at htri; rw [hdiff]
  linarith [happrox m (by omega) le_rfl hm_even, mul_le_mul_of_nonneg_left
    (by nlinarith : 1 + 2 * S + S * S ≤ 4) (mul_nonneg hε₀ (pow_nonneg hρ_pos.le m))]

/-- Uniform comparison estimate `\label{eq:endcompare}` (`R-bridges.tex`, lines 909--916):
there exists $\varepsilon_i \ge 0$ with $\varepsilon_i (\log |V_i|)^{3/2} \to 0$ such that
$|A_N(m, L) - A_{\mathbb{T}}(m, L) - s_N \beta_L^2| \le \varepsilon_i \rho^m$ uniformly for
even $m \le B \log |V_i|$ with $2 L < m$ and $L < g_i$. -/
theorem lemma_endcompare {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D) {c B : ℝ}
    (hc : 0 < c) (hB : 0 < B) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D)
    (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) :
    ∃ ε : ι → ℝ, (∀ i, 0 ≤ ε i) ∧
      Tendsto (fun i ↦ ε i * (Real.log (Fintype.card (V i) : ℝ)) ^ ((3 : ℝ) / 2)) l (𝓝 0) ∧
      ∀ i : ι, ∀ m L : ℕ, Even m → (m : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ) →
        2 * L < m → L < (G i).girth →
        |avoidingEndsProb (G i) (o i) D m L - treeAvoidingEndsProb D m L -
            stationaryWeight (G i) * truncatedBeta D L ^ 2| ≤ ε i * rho D ^ m := by
  classical
  obtain ⟨ε₀, hε₀_nn, hε₀_lim, hε₀_bd⟩ := lemma_approx hD hc hB o hR hvt hgirth hcard
  refine ⟨fun i ↦ 4 * ε₀ i, fun i ↦ mul_nonneg (by norm_num) (hε₀_nn i),
    by simpa [mul_assoc] using (hε₀_lim.const_mul 4), fun i m L hm_even hm_ub hLm hLg ↦ ?_⟩
  refine avoidingEndsProb_sub_treeAvoidingEndsProb_le (hR i).isRegularOfDegree hD (o i)
    ((hR i).not_isAcyclic hD) hm_even hLm hLg (hε₀_nn i) fun k hk1 hkm hk_even ↦ ?_
  simpa [trivialSpectralTerm_eq_stationaryWeight_of_even (G i) hk_even] using
    hε₀_bd i k hk1 (le_trans (by exact_mod_cast hkm) hm_ub)

/-- Two-sided first-return error estimate `\label{eq:firsterror}` (`R-bridges.tex`, lines
930--945): there exist $\varepsilon_i \ge 0$ with $\varepsilon_i (\log |V_i|)^{3/2} \to 0$ and
$C > 0$ depending only on $D, c, B$ such that eventually along `l`, for even $m \le B \log |V_i|$
and $1 \le L < m / 2$ with $L < g_i$, $|f_N(m) - f_{\mathbb{T}}(m) - s_N \beta_L^2| \le
C (t_m L^{-1/2} + s_N \rho^L + m s_N^2 + \varepsilon_i \rho^m)$. -/
theorem lemma_firsterror {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D) {c B : ℝ}
    (hc : 0 < c) (hB : 0 < B) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D)
    (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) :
    ∃ ε : ι → ℝ, ∃ C : ℝ, (∀ i, 0 ≤ ε i) ∧
      Tendsto (fun i ↦ ε i * (Real.log (Fintype.card (V i) : ℝ)) ^ ((3 : ℝ) / 2)) l (𝓝 0) ∧
      0 < C ∧ ∀ᶠ i in l, ∀ m L : ℕ, Even m →
        (m : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ) → 1 ≤ L → 2 * L < m →
        L < (G i).girth →
        |firstReturnProb (G i) (o i) D m - treeFirstReturnProb D m -
            stationaryWeight (G i) * truncatedBeta D L ^ 2| ≤
          C * (treeReturnProb D m * (L : ℝ) ^ (-(1 / 2 : ℝ)) +
            stationaryWeight (G i) * rho D ^ L + (m : ℝ) * stationaryWeight (G i) ^ 2 +
            ε i * rho D ^ m) := by
  classical
  obtain ⟨ε, hε_nn, hε_lim, hcomp⟩ := lemma_endcompare hD hc hB o hR hvt hgirth hcard
  obtain ⟨CT, hCT_pos, hT_bd⟩ := treeAvoidingEndsProb_sub_treeFirstReturnProb_le hD
  obtain ⟨CM, _, hM_bd⟩ := lemma_middle hD hc hB o hR hvt hgirth hcard
  refine ⟨ε, max 1 (CT + CM), hε_nn, hε_lim, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  filter_upwards [hM_bd] with i hi_mid m L hm_even hm_ub hL1 hLm hLg
  let Δ₁ := avoidingEndsProb (G i) (o i) D m L - treeAvoidingEndsProb D m L -
    stationaryWeight (G i) * truncatedBeta D L ^ 2
  let Δ₂ := avoidingEndsProb (G i) (o i) D m L - firstReturnProb (G i) (o i) D m
  let Δ₃ := treeAvoidingEndsProb D m L - treeFirstReturnProb D m
  have hcmp := hcomp i m L hm_even hm_ub hLm hLg
  have hEN_nn := avoidingEndsProb_sub_firstReturnProb_nonneg (G i) (o i) D (by omega : L < m)
  have hEN_bd := ((avoidingEndsProb_sub_firstReturnProb_le (hR i).isRegularOfDegree (by omega)
    (o i) hLm).trans (sum_le_sum_of_subset_of_nonneg (fun r hr ↦ by rw [mem_Icc] at hr ⊢; omega)
      fun _ _ _ ↦ mul_nonneg (returnProb_nonneg _ _ _) (returnProb_nonneg _ _ _))).trans
    (hi_mid m L hm_even hm_ub hL1 hLm).1
  obtain ⟨hET_nn, hET_bd⟩ := hT_bd m L hm_even hL1 hLm
  have h1 : |firstReturnProb (G i) (o i) D m - treeFirstReturnProb D m -
      stationaryWeight (G i) * truncatedBeta D L ^ 2| ≤ |Δ₁| + Δ₂ + Δ₃ := by
    rw [show firstReturnProb (G i) (o i) D m - treeFirstReturnProb D m -
        stationaryWeight (G i) * truncatedBeta D L ^ 2 = (Δ₁ - Δ₂) + Δ₃ by
          dsimp [Δ₁, Δ₂, Δ₃]; ring]
    have := abs_sub Δ₁ Δ₂; rw [abs_of_nonneg hEN_nn] at this
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hET_nn]; linarith)
  nlinarith [le_max_left (1 : ℝ) (CT + CM), le_max_right (1 : ℝ) (CT + CM), hCT_pos,
    mul_nonneg (hε_nn i) (pow_nonneg (rho_pos hD).le m),
    mul_nonneg (treeReturnProb_nonneg D m) (Real.rpow_nonneg (Nat.cast_nonneg L) (-(1 / 2 : ℝ))),
    mul_nonneg (stationaryWeight_nonneg (G i)) (pow_nonneg (rho_pos hD).le L),
    show (0 : ℝ) ≤ (m : ℝ) * stationaryWeight (G i) ^ 2 by positivity]

end ComparisonAndError

/-! ### 4. Critical-Window Ratio (`\label{eq:criticalratio}`) and `\label{eq:firstcritical}` -/

section CriticalFirstReturn

private lemma eventually_criticalWindow_ratio_sub_le {ι : Type*} {l : Filter ι} {D : ℕ}
    (hD : 3 ≤ D) {V : ι → Type*} [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) {w : ι → ℝ}
    (hw_nonneg : ∀ᶠ i in l, 0 ≤ w i)
    (hw : Tendsto (fun i ↦ w i / Real.log (Fintype.card (V i) : ℝ)) l (𝓝 0)) {η' : ℝ}
    (hη' : 0 < η') :
    ∀ᶠ i in l, 2 ≤ Fintype.card (V i) ∧ 0 < Real.log (Fintype.card (V i) : ℝ) ∧ 0 ≤ w i ∧
      ∀ m : ℕ, |(m : ℝ) - criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))| ≤ w i →
        |(m : ℝ) / Real.log (Fintype.card (V i) : ℝ) - (gamma D)⁻¹| ≤ η' := by
  filter_upwards [hcard.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)).eventually_gt_atTop 0,
    hw_nonneg, (tendsto_order.mp hw).2 (η' / 2) (half_pos hη'),
    ((Metric.tendsto_nhds.mp (tendsto_criticalCenter_div_log hD G hcard)) (η' / 2)
      (half_pos hη')).mono fun _ hi ↦ by rwa [Real.dist_eq] at hi] with i hN2 hLi hwi hwu hcu
  simp only [Function.comp_apply] at hLi
  refine ⟨hN2, hLi, hwi, fun m hm ↦ (abs_sub_le _ (criticalCenter D (bipartiteFactor (G i))
    (Fintype.card (V i)) / Real.log (Fintype.card (V i) : ℝ)) _).trans
    (by rw [← sub_div, abs_div, abs_of_pos hLi]; linarith [div_le_div_of_nonneg_right hm hLi.le])⟩

private lemma criticalWindow_mul_log_le {D : ℕ} (hD : 3 ≤ D) {logN mr : ℝ} (hLi : 0 < logN)
    (hm_sub : |mr / logN - (gamma D)⁻¹| ≤ (4 * gamma D)⁻¹) :
    3 / (4 * gamma D) * logN ≤ mr ∧ mr ≤ (2 / gamma D) * logN := by
  have hγ := gamma_pos hD; have hb := abs_le.mp hm_sub
  have h1 : (gamma D)⁻¹ - (4 * gamma D)⁻¹ = 3 / (4 * gamma D) := by field_simp [hγ.ne']; ring
  have h2 : (gamma D)⁻¹ + (4 * gamma D)⁻¹ ≤ 2 / gamma D := by field_simp [hγ.ne']; norm_num
  exact ⟨(le_div_iff₀ hLi).mp (by linarith), ((div_le_iff₀ hLi).mp (by linarith)).trans
    (mul_le_mul_of_nonneg_right h2 hLi.le)⟩

private lemma criticalWindow_two_mul_le {D n₀ m : ℕ} (hD : 3 ≤ D) {logN : ℝ}
    (hLbig : 4 * gamma D * ((2 * n₀ : ℕ) : ℝ) ≤ logN)
    (hm_lb : 3 / (4 * gamma D) * logN ≤ (m : ℝ)) : 2 * n₀ ≤ m := by
  have hγ := gamma_pos hD
  have h3 : 4 * gamma D * (3 / (4 * gamma D) * logN) = 3 * logN := by field_simp [hγ.ne']
  exact_mod_cast le_of_mul_le_mul_left (by nlinarith :
    4 * gamma D * ((2 * n₀ : ℕ) : ℝ) ≤ 4 * gamma D * (m : ℝ)) (by positivity)

/-- Critical-window odds ratio and subpolynomial comparison (`\label{eq:criticalratio}`,
`R-bridges.tex`, lines 950--953): uniformly over even integers `m` satisfying
$|m - m_N^*| \le w_N$ with $0 \le w_N = o(\log N)$, both
$(t_m / s_N) / e^{-\gamma (m - m_N^*)} \to 1$ and $s_N / t_m = N^{o(1)}$ hold. -/
theorem tendsto_treeReturnProb_div_stationaryWeight_critical_ratio {ι : Type*} {l : Filter ι}
    {D : ℕ} (hD : 3 ≤ D) {V : ι → Type*} [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) {w : ι → ℝ}
    (hw_nonneg : ∀ᶠ i in l, 0 ≤ w i)
    (hw : Tendsto (fun i ↦ w i / Real.log (Fintype.card (V i) : ℝ)) l (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ m : ℕ, Even m →
      |(m : ℝ) - criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))| ≤ w i →
      |(treeReturnProb D m / stationaryWeight (G i)) /
          Real.exp (-gamma D * ((m : ℝ) -
            criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i)))) - 1| ≤ ε) ∧
    (∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∀ m : ℕ, Even m →
      |(m : ℝ) - criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))| ≤ w i →
      |Real.log (stationaryWeight (G i) / treeReturnProb D m)| /
          Real.log (Fintype.card (V i) : ℝ) ≤ δ ∧
        (Fintype.card (V i) : ℝ) ^ (-δ) ≤ stationaryWeight (G i) / treeReturnProb D m ∧
        stationaryWeight (G i) / treeReturnProb D m ≤ (Fintype.card (V i) : ℝ) ^ δ) := by
  have hγ_pos := gamma_pos hD
  have hL_atTop : Tendsto (fun i ↦ Real.log (Fintype.card (V i) : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  have hpart1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ m : ℕ, Even m →
      |(m : ℝ) - criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))| ≤ w i →
      |(treeReturnProb D m / stationaryWeight (G i)) /
          Real.exp (-gamma D * ((m : ℝ) -
            criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i)))) - 1| ≤ ε := by
    intro ε hε
    let δ₁ : ℝ := min 1 (ε / 3); have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one (by positivity)
    let f : ℝ → ℝ := fun t ↦ (1 / (gamma D * t)) ^ ((3 : ℝ) / 2)
    obtain ⟨η₁, hη₁_pos, hη₁_bd⟩ := Metric.continuousAt_iff.mp
      (show ContinuousAt f (gamma D)⁻¹ from (continuousAt_const.div
        (continuousAt_const.mul continuousAt_id) (by simp [hγ_pos.ne'])).rpow continuousAt_const
        (Or.inr (by norm_num))) δ₁ hδ₁_pos
    obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp (treeReturnProb_even_asymptotic hD) δ₁ hδ₁_pos
    filter_upwards [eventually_criticalWindow_ratio_sub_le hD G hcard hw_nonneg hw
        (lt_min (by positivity) (half_pos hη₁_pos) : 0 < min ((4 * gamma D)⁻¹) (η₁ / 2)),
      hL_atTop.eventually_ge_atTop (4 * gamma D * ((2 * (n₀ + 1) : ℕ) : ℝ))]
      with i ⟨hN2, hLi, _, hm_rat⟩ hL_big m hm_even hm_win
    have hm_sub := hm_rat m hm_win
    have hm_ge := criticalWindow_two_mul_le hD hL_big
      (criticalWindow_mul_log_le hD hLi (hm_sub.trans (min_le_left _ _))).1
    obtain ⟨_, _⟩ := hm_even; let n : ℕ := m / 2; have hm_eq : m = 2 * n := by omega
    have hm_posR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hN_pos : (0 : ℝ) < Fintype.card (V i) := Nat.cast_pos.mpr (by omega)
    have ha_pos := bipartiteFactor_pos (G i)
    let q₁ := treeReturnProb D (2 * n) /
      (treeReturnConst D * ((2 * (n : ℝ)) ^ (-(3 / 2 : ℝ)) * rho D ^ (2 * n)))
    let q₂ := (Real.log (Fintype.card (V i) : ℝ) / (gamma D * (m : ℝ))) ^ ((3 : ℝ) / 2)
    have hQ1 : |q₁ - 1| ≤ δ₁ := (Real.dist_eq _ _ ▸ hn₀ n (by omega)).le
    have hQ2 : |q₂ - 1| ≤ δ₁ := le_of_lt <| by
      have h := hη₁_bd (hm_sub.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hη₁_pos)))
      rwa [Real.dist_eq, show f (gamma D)⁻¹ = 1 by simp [f, hγ_pos.ne'],
        show f ((m : ℝ) / Real.log (Fintype.card (V i) : ℝ)) = q₂ by
          dsimp only [f, q₂]; congr 1; field_simp [hLi.ne', hγ_pos.ne', hm_posR.ne']] at h
    have halg : (treeReturnProb D m / stationaryWeight (G i)) / Real.exp (-gamma D * ((m : ℝ) -
        criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i)))) = q₁ * q₂ := by
      dsimp only [q₁, q₂]
      rw [exp_neg_gamma_mul_sub_criticalCenter hD ha_pos hN2 (m : ℝ),
        exp_neg_gamma_mul_natCast hD m, stationaryWeight_def, ← hm_eq,
        ← (by exact_mod_cast hm_eq : (m : ℝ) = 2 * (n : ℝ)), Real.div_rpow hLi.le (by positivity),
        Real.mul_rpow hγ_pos.le hm_posR.le, show -(3 / 2 : ℝ) = -((3 : ℝ) / 2) by ring,
        Real.rpow_neg hLi.le, Real.rpow_neg hm_posR.le]
      field_simp [hN_pos.ne', ha_pos.ne', (treeReturnConst_pos hD).ne',
        pow_ne_zero m (rho_pos hD).ne', (Real.rpow_pos_of_pos hLi ((3 : ℝ) / 2)).ne',
        (Real.rpow_pos_of_pos hγ_pos ((3 : ℝ) / 2)).ne',
        (Real.rpow_pos_of_pos hm_posR ((3 : ℝ) / 2)).ne']
    have hq2_abs : |q₂| ≤ 1 + δ₁ := by
      have h := abs_sub_abs_le_abs_sub q₂ 1; rw [abs_one] at h; linarith
    have hprod := (abs_add_le ((q₁ - 1) * q₂) (q₂ - 1)).trans (by rw [abs_mul])
    rw [halg, show q₁ * q₂ - 1 = (q₁ - 1) * q₂ + (q₂ - 1) by ring]
    nlinarith [mul_le_mul hQ1 hq2_abs (abs_nonneg _) hδ₁_pos.le,
      min_le_left (1 : ℝ) (ε / 3), min_le_right (1 : ℝ) (ε / 3)]
  refine ⟨hpart1, fun δ hδ ↦ ?_⟩
  filter_upwards [hpart1 (1 / 2) (by norm_num), hcard.eventually_ge_atTop 2,
    hL_atTop.eventually_gt_atTop (max 0 (2 * Real.log 2 / δ)), hw_nonneg,
    (tendsto_order.mp hw).2 (δ / (2 * gamma D)) (by positivity)]
    with i hi12 hN2 hLi _ hwi_ub m hm_even hm_win
  have hLi_pos : 0 < Real.log (Fintype.card (V i) : ℝ) := (le_max_left _ _).trans_lt hLi
  have hN_pos : (0 : ℝ) < Fintype.card (V i) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < stationaryWeight (G i) := by
    rw [stationaryWeight_def]; exact div_pos (bipartiteFactor_pos (G i)) hN_pos
  have ht_pos := treeReturnProb_even_pos hD hm_even
  let ex := gamma D * ((m : ℝ) - criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i)))
  let Q := (treeReturnProb D m / stationaryWeight (G i)) / Real.exp (-ex)
  have hQ_pos : 0 < Q := div_pos (div_pos ht_pos hs_pos) (Real.exp_pos _)
  have hQinv : (1 / 2 : ℝ) ≤ Q⁻¹ ∧ Q⁻¹ ≤ 2 := by
    have := mul_inv_cancel₀ hQ_pos.ne'
    have := abs_le.mp (by simpa only [Q, ex, neg_mul] using hi12 m hm_even hm_win)
    exact ⟨by nlinarith, by nlinarith⟩
  have hlog_st : |Real.log (stationaryWeight (G i) / treeReturnProb D m)| ≤
      δ * Real.log (Fintype.card (V i) : ℝ) := by
    have hlog_Q : |Real.log Q⁻¹| ≤ Real.log 2 := abs_le.mpr ⟨by
      linarith [Real.log_le_log (by norm_num) hQinv.1,
        show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]],
      Real.log_le_log (inv_pos.mpr hQ_pos) hQinv.2⟩
    have h1 := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hLi)
    have h2 := (div_lt_iff₀ hLi_pos).mp hwi_ub
    have hγ : (δ / (2 * gamma D)) * gamma D = δ / 2 := by field_simp [hγ_pos.ne']
    have hex : |ex| ≤ gamma D * w i := by
      rw [abs_mul, abs_of_pos hγ_pos]; exact mul_le_mul_of_nonneg_left hm_win hγ_pos.le
    rw [show stationaryWeight (G i) / treeReturnProb D m = Q⁻¹ * Real.exp ex by
        dsimp only [Q]; rw [inv_div, Real.exp_neg]; field_simp [hs_pos.ne', ht_pos.ne'],
      Real.log_mul (inv_pos.mpr hQ_pos).ne' (Real.exp_pos _).ne', Real.log_exp]
    exact (abs_add_le _ _).trans (by nlinarith [hγ_pos])
  have hst_exp := abs_le.mp hlog_st
  refine ⟨(div_le_iff₀ hLi_pos).mpr hlog_st, ?_, ?_⟩ <;>
  · rw [Real.rpow_def_of_pos hN_pos, mul_comm, ← Real.exp_log (div_pos hs_pos ht_pos)]
    exact Real.exp_le_exp.mpr (by linarith)

/-- Uniform critical-window first-return estimate `\label{eq:firstcritical}` of Theorem
`thm:critical` (`R-bridges.tex`, lines 239--245 and 881--963): under the hypotheses of Theorem
`thm:main`, let $w_N \ge 0$ satisfy $w_N = o(\log N)$. Uniformly over even integers $m$ with
$|m - m_N^*| \le w_N$,
$f_N(m) = \beta^2 s_N + f_{\mathbb{T}}(m) + o(t_m) = \beta^2 s_N + (1 + o(1)) \alpha^2 t_m$. -/
theorem firstReturnProb_critical_uniform {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D)
    {c : ℝ} (hc : 0 < c) {V : ι → Type*} [∀ i, Fintype (V i)] {G : ∀ i, SimpleGraph (V i)}
    (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D) (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) {w : ι → ℝ}
    (hw_nonneg : ∀ᶠ i in l, 0 ≤ w i)
    (hw : Tendsto (fun i ↦ w i / Real.log (Fintype.card (V i) : ℝ)) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ m : ℕ, Even m →
      |(m : ℝ) - criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))| ≤ w i →
      |firstReturnProb (G i) (o i) D m - beta D ^ 2 * stationaryWeight (G i) -
          treeFirstReturnProb D m| ≤ ε * treeReturnProb D m ∧
        |firstReturnProb (G i) (o i) D m - beta D ^ 2 * stationaryWeight (G i) -
          alpha D ^ 2 * treeReturnProb D m| ≤ ε * treeReturnProb D m := by
  intro ε hε
  have hγ_pos := gamma_pos hD
  have hL_atTop : Tendsto (fun i ↦ Real.log (Fintype.card (V i) : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  have hi_half_ev : ∀ᶠ i in l, ∀ m : ℕ, Even m →
      |(m : ℝ) - criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))| ≤ w i →
      |firstReturnProb (G i) (o i) D m - beta D ^ 2 * stationaryWeight (G i) -
          treeFirstReturnProb D m| ≤ (ε / 2) * treeReturnProb D m := by
    let B : ℝ := 2 / gamma D; have hB_pos : 0 < B := by positivity
    let η : ℝ := min (c / 2) ((4 * gamma D)⁻¹)
    have hη_pos : 0 < η := lt_min (half_pos hc) (by positivity)
    let L : ι → ℕ := fun i ↦ ⌊η * Real.log (Fintype.card (V i) : ℝ)⌋₊
    obtain ⟨ε₀, C₁, hε₀_nn, hε₀_lim, _, hfirst_ev⟩ :=
      lemma_firsterror hD hc hB_pos o hR hvt hgirth hcard
    obtain ⟨cD, _, hcD_pos, _, hcD_bd⟩ := exists_treeReturnProb_even_bounds hD
    let C : ℝ := C₁ + 2; have hC_pos : 0 < C := by positivity
    let τ : ℝ := (ε / 2) / (4 * C); have hτ_pos : 0 < τ := by positivity
    have hL_nat : Tendsto L l atTop := tendsto_atTop.mpr fun b ↦
      ((hL_atTop.const_mul_atTop hη_pos).eventually_ge_atTop (b : ℝ)).mono fun _ ↦ Nat.le_floor
    have hterm1_ev := (hL_nat.eventually_ge_atTop 1).and (((tendsto_order.mp
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.comp hL_nat))).2 τ hτ_pos).mono fun _ h ↦ h.le)
    have hterm2_ev : ∀ᶠ i in l, Real.exp (gamma D) *
        Real.exp (-(gamma D * η / 2) * Real.log (Fintype.card (V i) : ℝ)) ≤ τ :=
      ((tendsto_order.mp (show Tendsto (fun i ↦ Real.exp (gamma D) * Real.exp
        (-(gamma D * η / 2) * Real.log (Fintype.card (V i) : ℝ))) l (𝓝 0) from by
          simpa using (Real.tendsto_exp_atBot.comp (hL_atTop.const_mul_atTop_of_neg
            (neg_lt_zero.mpr (by positivity)))).const_mul _)).2 τ hτ_pos).mono fun _ h ↦ h.le
    have hterm3_ev : ∀ᶠ i in l, 2 * B * Real.log (Fintype.card (V i) : ℝ) *
        (Fintype.card (V i) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ τ := by
      filter_upwards [(tendsto_order.mp (by simpa using
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (hL_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).const_mul (4 * B))).2
        τ hτ_pos, hcard.eventually_ge_atTop 1] with i _ hN1
      rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (by omega)), mul_neg, mul_comm _ (1 / 2 : ℝ),
        one_div]; linarith
    have hterm4_ev : ∀ᶠ i in l, (2 * B) ^ ((3 : ℝ) / 2) / cD *
        (ε₀ i * Real.log (Fintype.card (V i) : ℝ) ^ ((3 : ℝ) / 2)) ≤ τ :=
      ((tendsto_order.mp <| by simpa using hε₀_lim.const_mul ((2 * B) ^ (3 / 2 : ℝ) / cD)).2
        τ hτ_pos).mono fun _ h ↦ h.le
    filter_upwards [hfirst_ev, (tendsto_treeReturnProb_div_stationaryWeight_critical_ratio
        hD G hcard hw_nonneg hw).2 (min (gamma D * η / 2) (1 / 2))
        (lt_min (by positivity) (by norm_num)),
      eventually_criticalWindow_ratio_sub_le hD G hcard hw_nonneg hw
        (by positivity : 0 < (4 * gamma D)⁻¹),
      hL_atTop.eventually_ge_atTop (1 / B), hterm1_ev, hterm2_ev, hterm3_ev, hterm4_ev] with
      i hi_first hi_rat ⟨_, hLi, _, hm_rat⟩ hLB ⟨hL1, ht1⟩ ht2 ht3 ht4 m hm_even hm_win
    obtain ⟨_, hm_ub⟩ := criticalWindow_mul_log_le hD hLi (hm_rat m hm_win)
    have hL_le := Nat.floor_le (mul_nonneg hη_pos.le hLi.le)
    have hLm : 2 * L i < m := by
      have : 2 * η ≤ 2 * (4 * gamma D)⁻¹ := by linarith [min_le_right (c / 2) (4 * gamma D)⁻¹]
      have : 2 * (4 * gamma D)⁻¹ < 3 / (4 * gamma D) := by field_simp [hγ_pos.ne']; norm_num
      exact_mod_cast (show ((2 * L i : ℕ) : ℝ) < (m : ℝ) by push_cast; nlinarith)
    have hLg : L i < (G i).girth := by
      exact_mod_cast (hL_le.trans (mul_le_mul_of_nonneg_right (min_le_left (c / 2) _)
        hLi.le)).trans_lt ((mul_lt_mul_of_pos_right (half_lt_self hc) hLi).trans_le (hgirth i))
    have hfe := hi_first m (L i) hm_even hm_ub hL1 hLm hLg
    have hs_nn := stationaryWeight_nonneg (G i)
    have hβ2_bd : |truncatedBeta D (L i) ^ 2 - beta D ^ 2| ≤ 2 * rho D ^ L i := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg
        (add_nonneg ((beta_pos hD).le.trans (beta_le_truncatedBeta hD (L i))) (beta_pos hD).le)]
      exact mul_le_mul (by linarith [truncatedBeta_le_one D (L i), beta_lt_one hD])
        (abs_truncatedBeta_sub_beta_le hD (L i)) (abs_nonneg _) (by positivity)
    let d₁ := firstReturnProb (G i) (o i) D m - treeFirstReturnProb D m -
      stationaryWeight (G i) * truncatedBeta D (L i) ^ 2
    have h2_abs := abs_add_le d₁ (stationaryWeight (G i) * (truncatedBeta D (L i) ^ 2 - beta D ^ 2))
    rw [abs_mul, abs_of_nonneg hs_nn, show d₁ + stationaryWeight (G i) *
        (truncatedBeta D (L i) ^ 2 - beta D ^ 2) = firstReturnProb (G i) (o i) D m -
        beta D ^ 2 * stationaryWeight (G i) - treeFirstReturnProb D m by dsimp [d₁]; ring] at h2_abs
    have hN_pos : (0 : ℝ) < Fintype.card (V i) := Nat.cast_pos.mpr (by omega)
    have hN1 : (1 : ℝ) ≤ Fintype.card (V i) := Nat.one_le_cast.mpr (by omega)
    have ht_pos := treeReturnProb_even_pos hD hm_even
    obtain ⟨_, _, hst_hi⟩ := hi_rat m hm_even hm_win
    have h_t2 : stationaryWeight (G i) * rho D ^ L i ≤ τ * treeReturnProb D m := by
      have hL_fl := Nat.sub_one_lt_floor (η * Real.log (Fintype.card (V i) : ℝ))
      have hprod : (Fintype.card (V i) : ℝ) ^ (gamma D * η / 2) * rho D ^ L i ≤ τ := by
        rw [← Real.exp_add] at ht2
        rw [Real.rpow_def_of_pos hN_pos, ← exp_neg_gamma_mul_natCast hD (L i), ← Real.exp_add]
        exact (Real.exp_le_exp.mpr (by nlinarith)).trans ht2
      have hst2 := hst_hi.trans (Real.rpow_le_rpow_of_exponent_le hN1 (min_le_left _ _))
      exact ((mul_le_mul_of_nonneg_right ((div_le_iff₀ ht_pos).mp hst2)
        (pow_nonneg (rho_pos hD).le _)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right hprod ht_pos.le)
    have h_t3 : (m : ℝ) * stationaryWeight (G i) ^ 2 ≤ τ * treeReturnProb D m := by
      have hs_ub : stationaryWeight (G i) ≤ 2 / (Fintype.card (V i) : ℝ) := by
        rw [stationaryWeight_def]
        exact div_le_div_of_nonneg_right (bipartiteFactor_le_two (G i)) hN_pos.le
      have hN12 : (Fintype.card (V i) : ℝ) ^ (1 / 2 : ℝ) / (Fintype.card (V i) : ℝ) =
          (Fintype.card (V i) : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]; norm_num
      have hprod : (m : ℝ) * stationaryWeight (G i) * (Fintype.card (V i) : ℝ) ^ (1 / 2 : ℝ) ≤
          τ := by
        have h := mul_le_mul_of_nonneg_right (mul_le_mul hm_ub hs_ub hs_nn
          (mul_nonneg hB_pos.le hLi.le)) (Real.rpow_nonneg hN_pos.le (1 / 2 : ℝ))
        rw [show B * Real.log (Fintype.card (V i) : ℝ) * (2 / (Fintype.card (V i) : ℝ)) *
            (Fintype.card (V i) : ℝ) ^ (1 / 2 : ℝ) = 2 * B * Real.log (Fintype.card (V i) : ℝ) *
            ((Fintype.card (V i) : ℝ) ^ (1 / 2 : ℝ) / (Fintype.card (V i) : ℝ)) by ring, hN12] at h
        exact h.trans ht3
      have hst3 := hst_hi.trans (Real.rpow_le_rpow_of_exponent_le hN1 (min_le_right _ _))
      exact ((show (m : ℝ) * stationaryWeight (G i) ^ 2 = (m : ℝ) * stationaryWeight (G i) *
          stationaryWeight (G i) by ring).symm ▸ (mul_le_mul_of_nonneg_left
        ((div_le_iff₀ ht_pos).mp hst3) (mul_nonneg (Nat.cast_nonneg m) hs_nn)).trans_eq
        (by ring)).trans (mul_le_mul_of_nonneg_right hprod ht_pos.le)
    have h_t4 : ε₀ i * rho D ^ m ≤ τ * treeReturnProb D m := by
      have h1BL : 1 ≤ B * Real.log (Fintype.card (V i) : ℝ) := (div_le_iff₀' hB_pos).mp hLB
      have hden := Real.rpow_pos_of_pos (by positivity : 0 < (m : ℝ) + 1) ((3 : ℝ) / 2)
      have hcD_m := mul_le_mul_of_nonneg_left (hcD_bd m hm_even).1 hden.le
      rw [mul_left_comm, mul_div_cancel₀ _ hden.ne'] at hcD_m
      have h1 := div_le_div_of_nonneg_right (hcD_m.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (by linarith [show (0 : ℝ) ≤ m by positivity] :
          (m : ℝ) + 1 ≤ 2 * B * Real.log (Fintype.card (V i) : ℝ))
          (by positivity : (0 : ℝ) ≤ 3 / 2)) ht_pos.le)) hcD_pos.le
      rw [mul_div_cancel_left₀ _ hcD_pos.ne', Real.mul_rpow (by positivity) hLi.le] at h1
      exact ((mul_le_mul_of_nonneg_left h1 (hε₀_nn i)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right ht4 ht_pos.le)
    have hε_eq : C * (4 * (τ * treeReturnProb D m)) = (ε / 2) * treeReturnProb D m := by
      dsimp only [τ]; field_simp [hC_pos.ne']
    dsimp only [C] at hε_eq ⊢; dsimp only [d₁] at h2_abs; dsimp only [Function.comp_apply] at ht1
    nlinarith [mul_le_mul_of_nonneg_left hβ2_bd hs_nn, mul_le_mul_of_nonneg_right ht1 ht_pos.le,
      mul_nonneg (treeReturnProb_nonneg D m) (Real.rpow_nonneg (Nat.cast_nonneg (L i))
        (-(1 / 2 : ℝ))), mul_nonneg (hε₀_nn i) (pow_nonneg (rho_pos hD).le m),
      show (0 : ℝ) ≤ (m : ℝ) * stationaryWeight (G i) ^ 2 by positivity]
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp (treeFirstReturnProb_even_asymptotic hD)
    (ε / 2) (half_pos hε)
  filter_upwards [hi_half_ev, eventually_criticalWindow_ratio_sub_le hD G hcard hw_nonneg hw
      (by positivity : 0 < (4 * gamma D)⁻¹),
    hL_atTop.eventually_ge_atTop (4 * gamma D * ((2 * n₀ : ℕ) : ℝ))]
    with i hi_half ⟨_, hLi, _, hm_rat⟩ hLi_big m hm_even hm_win
  refine ⟨(hi_half m hm_even hm_win).trans (by nlinarith [treeReturnProb_nonneg D m]), ?_⟩
  have hm_ge := criticalWindow_two_mul_le hD hLi_big
    (criticalWindow_mul_log_le hD hLi (hm_rat m hm_win)).1
  have ⟨_, _⟩ := hm_even; let n : ℕ := m / 2; have hm_eq : m = 2 * n := by omega
  have hαt_pos : 0 < alpha D ^ 2 * treeReturnProb D (2 * n) :=
    hm_eq ▸ mul_pos (sq_pos_of_pos (alpha_pos hD)) (treeReturnProb_even_pos hD hm_even)
  have hf_diff : |treeFirstReturnProb D m - alpha D ^ 2 * treeReturnProb D m| ≤
      (ε / 2) * treeReturnProb D m := by
    have h0 := mul_le_mul_of_nonneg_right ((Real.dist_eq _ _ ▸ hn₀ n (by omega : n₀ ≤ n)).le)
      (abs_nonneg (alpha D ^ 2 * treeReturnProb D (2 * n)))
    rw [← abs_mul, sub_mul, one_mul, div_mul_cancel₀ _ hαt_pos.ne', abs_of_pos hαt_pos,
      ← hm_eq] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (treeReturnProb_nonneg D m)
      (by nlinarith [alpha_pos hD, alpha_lt_one hD])) (by positivity))
  have htri := abs_add_le (firstReturnProb (G i) (o i) D m - beta D ^ 2 * stationaryWeight (G i) -
    treeFirstReturnProb D m) (treeFirstReturnProb D m - alpha D ^ 2 * treeReturnProb D m)
  rw [sub_add_sub_cancel] at htri; linarith [hi_half m hm_even hm_win]

end CriticalFirstReturn

end Papers.arxiv_2609_35213
