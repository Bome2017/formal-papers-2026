module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcui Zhao, Lidong Wang, "Shadowing
   property and transitivity of a set-valued map and its inverse limit", arXiv:2607.17325,
   https://arxiv.org/abs/2607.17325. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17325.Defs

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# Equivalence of Mixing and Specification Properties Under Shadowing

Formalization of Section 4 (`\label{sectran}`, Lemma 4.1 and Corollary 4.2) of Zhao and Wang
(`arXiv:2607.17325`), proving under standard Lean axioms that for a nonempty closed-valued upper
hemicontinuous set-valued map $F : X \to 2^X$ on a compact metric space $X$ with the shadowing
property, the following five properties are mutually equivalent:

1. total transitivity (`SetValuedIsTotallyTransitive F`),
2. weak mixing (`SetValuedIsWeaklyMixing F`),
3. topological mixing (`SetValuedIsTopologicallyMixing F`),
4. the specification property (`SetValuedHasSpecification F`),
5. chain mixing (`SetValuedIsChainMixing F`).

## Main declarations

- `setValuedIsTopologicallyMixing_iff_chainMixing`: equivalence of topological mixing and chain
  mixing for a nonempty closed-valued upper hemicontinuous set-valued map with shadowing.
- `mixing_equivalence_tfae`: `List.TFAE` equivalence of total transitivity, weak mixing,
  topological mixing, specification, and chain mixing under shadowing (Corollary 4.2).

## Source correspondence

Corresponds to `arxiv.tex`, Section 4:
- Lemma 4.1: `setValuedIsTopologicallyMixing_iff_chainMixing`.
- Corollary 4.2 (unlabeled, lines 343–356): `mixing_equivalence_tfae`.
-/

@[expose] public section

namespace Papers.arxiv_2607_17325

open Filter Set Topology

/-! ### Orbit extension, iterate composition, and finite-cover helpers -/

section Helpers

private def mixExtendOrbit {X : Type*} (g : X → X) (M : ℕ) (u : ℕ → X) : ℕ → X
  | 0 => u 0
  | j + 1 => if j < M then u (j + 1) else g (mixExtendOrbit g M u j)

private lemma mixExtendOrbit_eq_of_le {X : Type*} (g : X → X) (M : ℕ) (u : ℕ → X) {j : ℕ}
    (hj : j ≤ M) : mixExtendOrbit g M u j = u j := by
  induction j with
  | zero => rfl
  | succ j _ =>
    simp only [mixExtendOrbit]
    exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (Nat.lt_of_succ_le hj))

private lemma setValuedIter_add {X : Type*} (F : X → Set X) (a b : ℕ) (x : X) :
    setValuedIter F (a + b) x = ⋃ y ∈ setValuedIter F a x, setValuedIter F b y := by
  induction b with
  | zero =>
    ext z
    simp
  | succ b ih =>
    rw [← Nat.add_assoc, setValuedIter_succ, ih]
    ext z
    simp only [setValuedIter_succ, mem_iUnion, exists_prop]
    exact ⟨fun ⟨w, ⟨y, hy, hw⟩, hz⟩ ↦ ⟨y, hy, w, hw, hz⟩,
      fun ⟨y, hy, w, hw, hz⟩ ↦ ⟨w, ⟨y, hy, hw⟩, hz⟩⟩

private lemma setValuedIter_mul {X : Type*} (F : X → Set X) (k m : ℕ) (x : X) :
    setValuedIter (setValuedIter F k) m x = setValuedIter F (k * m) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [setValuedIter_succ, ih, Nat.mul_succ, setValuedIter_add]

private lemma exists_finset_ball_cover {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {r : ℝ} (hr : 0 < r) :
    ∃ C : Finset X, ∀ x : X, ∃ c ∈ C, x ∈ Metric.ball c r := by
  obtain ⟨C, hC⟩ := isCompact_univ.elim_finite_subcover
    (fun c : X ↦ Metric.ball c r) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩)
  refine ⟨C, fun x ↦ ?_⟩
  have hx := hC (mem_univ x)
  simp only [mem_iUnion, exists_prop] at hx
  exact hx

end Helpers

/-! ### Lemma 4.1: Topological mixing and chain mixing under shadowing -/

section MixingAndChainMixing

/-- Lemma 4.1: for a nonempty closed-valued set-valued map `F : X → 2^X` on a
metric space `X` with the shadowing property, `F` is topologically mixing if and only if `F` is
chain mixing (generalizes Lemma 4.1 without compactness or upper hemicontinuity). -/
theorem setValuedIsTopologicallyMixing_iff_chainMixing {X : Type*} [MetricSpace X]
    {F : X → Set X} (hFcl : IsNonemptyClosedValued F)
    (hshad : SetValuedHasShadowing F) :
    SetValuedIsTopologicallyMixing F ↔ SetValuedIsChainMixing F := by
  constructor
  · intro hmix x y δ hδ
    let U : Set X := {w : X | Metric.infDist w (F x) < δ}
    have hU : IsOpen U := isOpen_lt (Metric.continuous_infDist_pt (F x)) continuous_const
    obtain ⟨w₀, hw₀⟩ := (hFcl x).1
    have hUne : U.Nonempty := ⟨w₀, by simpa [U, Metric.infDist_zero_of_mem hw₀] using hδ⟩
    let V : Set X := Metric.ball y δ
    have hV : IsOpen V := Metric.isOpen_ball
    have hVne : V.Nonempty := Metric.nonempty_ball.mpr hδ
    obtain ⟨M, hM⟩ := hmix U V hU hUne hV hVne
    refine ⟨M + 2, fun n hn _ ↦ ?_⟩
    let m : ℕ := n - 1
    have hm_ge : M ≤ m := by omega
    have hm1 : 1 ≤ m := by omega
    obtain ⟨yn, hyn_img, hyn_V⟩ := hM m hm_ge
    obtain ⟨z₁, hz₁_U, hyn_iter⟩ := mem_setValuedImageIter_iff.mp hyn_img
    obtain ⟨z, hz0, hzm, hz_orb⟩ := mem_setValuedIter_iff_exists_chain.mp hyn_iter
    let u : ℕ → X := fun i ↦ if i = 0 then x else if i < n then z (i - 1) else y
    refine ⟨u, by simp [u], ?_, fun i hi ↦ ?_⟩
    · have hne : n ≠ 0 := by omega
      simp [u, hne]
    · by_cases hi0 : i = 0
      · subst hi0
        have hu0 : u 0 = x := by simp [u]
        have hu1 : u 1 = z₁ := by
          have h1 : (1 : ℕ) ≠ 0 := by omega
          have h2 : 1 < n := by omega
          simp [u, h1, h2, hz0]
        rw [hu0, hu1]
        exact hz₁_U
      · by_cases hi_last : i + 1 < n
        · have hui : u i = z (i - 1) := by
            have hlt : i < n := by omega
            simp [u, hi0, hlt]
          have hui1 : u (i + 1) = z i := by
            have hsub : i + 1 - 1 = i := by omega
            simp [u, hi_last, hsub]
          rw [hui, hui1]
          have hstep : z ((i - 1) + 1) ∈ F (z (i - 1)) := hz_orb (i - 1) (by omega)
          have hidx : (i - 1) + 1 = i := by omega
          rw [hidx] at hstep
          rw [Metric.infDist_zero_of_mem hstep]
          exact hδ
        · have hieq : i = n - 1 := by omega
          subst hieq
          have hui : u (n - 1) = z (m - 1) := by
            have hne : n - 1 ≠ 0 := by omega
            have hlt : n - 1 < n := by omega
            simp [u, hne, hlt, m]
          have hui1 : u ((n - 1) + 1) = y := by
            have hlt : ¬ (n - 1) + 1 < n := by omega
            simp [u, hlt]
          rw [hui, hui1]
          have hstep : z ((m - 1) + 1) ∈ F (z (m - 1)) := hz_orb (m - 1) (by omega)
          have hidx : (m - 1) + 1 = m := by omega
          rw [hidx, hzm] at hstep
          have hdist : dist yn y < δ := Metric.mem_ball.mp hyn_V
          calc Metric.infDist y (F (z (m - 1)))
              ≤ dist y yn := Metric.infDist_le_dist_of_mem hstep
            _ = dist yn y := dist_comm _ _
            _ < δ := hdist
  · intro hcm U V hU ⟨x, hxU⟩ hV ⟨y, hyV⟩
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hU x hxU
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hV y hyV
    let ε : ℝ := min r₁ r₂
    have hε : 0 < ε := lt_min hr₁ hr₂
    obtain ⟨δ, hδ, hsh⟩ := hshad ε hε
    obtain ⟨N, hN⟩ := hcm x y δ hδ
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    obtain ⟨w, hw0, hwn, hw_chain⟩ :=
      hN n (le_trans (le_max_left N 1) hn) (le_trans (le_max_right N 1) hn)
    choose g hg using fun a : X ↦ (hFcl a).1
    let wExt : ℕ → X := mixExtendOrbit g n w
    have hw_po : IsSetValuedDeltaPseudoOrbit F δ wExt := by
      intro i
      by_cases hi : i < n
      · change Metric.infDist (mixExtendOrbit g n w (i + 1)) (F (mixExtendOrbit g n w i)) < δ
        rw [mixExtendOrbit_eq_of_le g n w hi.le,
          mixExtendOrbit_eq_of_le g n w (Nat.succ_le_of_lt hi)]
        exact hw_chain i hi
      · have hmem : wExt (i + 1) ∈ F (wExt i) := by
          change (if i < n then w (i + 1) else g (mixExtendOrbit g n w i)) ∈
            F (mixExtendOrbit g n w i)
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hi h))]
          exact hg (mixExtendOrbit g n w i)
        rw [Metric.infDist_zero_of_mem hmem]
        exact hδ
    obtain ⟨z, hz_orb, hz_dist⟩ := hsh wExt hw_po
    have hz0_U : z 0 ∈ U := by
      apply hball₁
      rw [Metric.mem_ball]
      have h0 : wExt 0 = x := by
        change mixExtendOrbit g n w 0 = x
        rw [mixExtendOrbit_eq_of_le g n w (Nat.zero_le n), hw0]
      rw [← h0]
      exact lt_of_lt_of_le (hz_dist 0) (min_le_left _ _)
    have hzn_V : z n ∈ V := by
      apply hball₂
      rw [Metric.mem_ball]
      have hn' : wExt n = y := by
        change mixExtendOrbit g n w n = y
        rw [mixExtendOrbit_eq_of_le g n w le_rfl, hwn]
      rw [← hn']
      exact lt_of_lt_of_le (hz_dist n) (min_le_right _ _)
    have hzn_iter : z n ∈ setValuedIter F n (z 0) :=
      mem_setValuedIter_iff_exists_chain.mpr ⟨z, rfl, rfl, fun i _ ↦ hz_orb i⟩
    exact ⟨z n, mem_setValuedImageIter_iff.mpr ⟨z 0, hz0_U, hzn_iter⟩, hzn_V⟩

end MixingAndChainMixing

/-! ### Corollary 4.2: Five-way equivalence under shadowing -/

section CorollaryMixingEquivalence

private lemma setValuedIsTopologicallyMixing_of_hasSpecification {X : Type*} [PseudoMetricSpace X]
    {F : X → Set X} (hFcl : IsNonemptyClosedValued F) (hspec : SetValuedHasSpecification F) :
    SetValuedIsTopologicallyMixing F := by
  intro U V hU ⟨x, hxU⟩ hV ⟨y, hyV⟩
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hV y hyV
  let ε : ℝ := min r₁ r₂
  have hε : 0 < ε := lt_min hr₁ hr₂
  obtain ⟨M, hM⟩ := hspec ε hε
  choose g hg using fun a : X ↦ (hFcl a).1
  let orb : X → ℕ → X := fun a ↦ Nat.rec a (fun _ prev ↦ g prev)
  have horb_is : ∀ a : X, IsSetValuedOrbit F (orb a) := fun a i ↦ hg (orb a i)
  refine ⟨M, fun n hn ↦ ?_⟩
  let xSeq : Fin 2 → ℕ → X := ![orb x, orb y]
  let a : Fin 2 → ℕ := ![0, n]
  let b : Fin 2 → ℕ := ![0, n]
  have hxSeq : ∀ j : Fin 2, IsSetValuedOrbit F (xSeq j) := by
    intro j
    fin_cases j
    · exact horb_is x
    · exact horb_is y
  have hab : ∀ j : Fin 2, a j ≤ b j := by
    intro j
    fin_cases j <;> simp [a, b]
  have hgap : ∀ (j : ℕ) (hj : j + 1 < 2), b ⟨j, Nat.lt_of_succ_lt hj⟩ + M ≤ a ⟨j + 1, hj⟩ := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simpa [a, b] using hn
  obtain ⟨z, hz_orb, hz_bound⟩ := hM 2 (by norm_num) xSeq hxSeq a b hab hgap
  have hz0_U : z 0 ∈ U := by
    apply hball₁
    rw [Metric.mem_ball]
    have h0 := hz_bound 0 0 le_rfl le_rfl
    simp only [xSeq, a, Matrix.cons_val_zero, Nat.sub_self, orb] at h0
    exact lt_of_lt_of_le h0 (min_le_left _ _)
  have hzn_V : z n ∈ V := by
    apply hball₂
    rw [Metric.mem_ball]
    have hn' := hz_bound 1 n le_rfl le_rfl
    simp only [xSeq, a, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.sub_self, orb] at hn'
    exact lt_of_lt_of_le hn' (min_le_right _ _)
  have hzn_iter : z n ∈ setValuedIter F n (z 0) :=
    mem_setValuedIter_iff_exists_chain.mpr ⟨z, rfl, rfl, fun i _ ↦ hz_orb i⟩
  exact ⟨z n, mem_setValuedImageIter_iff.mpr ⟨z 0, hz0_U, hzn_iter⟩, hzn_V⟩

private lemma setValuedIsWeaklyMixing_of_isTopologicallyMixing {X : Type*} [TopologicalSpace X]
    {F : X → Set X} (hmix : SetValuedIsTopologicallyMixing F) :
    SetValuedIsWeaklyMixing F := by
  intro U V hU hUne hV hVne
  obtain ⟨M, hM⟩ := hmix U V hU hUne hV hVne
  refine ⟨fun i ↦ M + i, fun i j hij ↦ Nat.add_lt_add_left hij M, fun i _ j _ ↦ ?_⟩
  exact hM (M + i + j) (by omega)

private lemma setValuedIsTotallyTransitive_of_isWeaklyMixing {X : Type*} [TopologicalSpace X]
    {F : X → Set X} (hwm : SetValuedIsWeaklyMixing F) :
    SetValuedIsTotallyTransitive F := by
  intro k hk U V hU hUne hV hVne
  obtain ⟨s, _, hs⟩ := hwm U V hU hUne hV hVne
  let r : ℕ := s k % k
  let j : ℕ := if r = 0 then 0 else k - r
  have hj_le : j ≤ k := by
    dsimp only [j, r]
    split_ifs with hr0 <;> omega
  have hkm_ex : ∃ m : ℕ, k * m = s k + j := by
    dsimp only [j, r]
    split_ifs with hr0
    · refine ⟨s k / k, ?_⟩
      have hdiv_mod := Nat.div_add_mod (s k) k
      omega
    · refine ⟨s k / k + 1, ?_⟩
      have hdiv_mod := Nat.div_add_mod (s k) k
      have hmod_lt := Nat.mod_lt (s k) (by omega : 0 < k)
      rw [Nat.mul_add, Nat.mul_one]
      omega
  obtain ⟨m, hkm⟩ := hkm_ex
  obtain ⟨y, hy_img, hy_V⟩ := hs k hk j hj_le
  rw [← hkm] at hy_img
  obtain ⟨x, hxU, hy_iter⟩ := mem_setValuedImageIter_iff.mp hy_img
  rw [← setValuedIter_mul] at hy_iter
  exact ⟨m, y, mem_setValuedImageIter_iff.mpr ⟨x, hxU, hy_iter⟩, hy_V⟩

private lemma surjective_of_isTopologicallyMixing {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {F : X → Set X} (hFcl : IsNonemptyClosedValued F)
    (hF : UpperHemicontinuous F) (hmix : SetValuedIsTopologicallyMixing F) :
    ∀ y : X, ∃ x : X, y ∈ F x := by
  have hG : HasClosedGraph F := hasClosedGraph_of_upperHemicontinuous hF (fun x ↦ (hFcl x).2)
  let img : Set X := ⋃ x : X, F x
  have himg_eq : img = Prod.snd '' {p : X × X | p.2 ∈ F p.1} := by
    ext y
    simp [img]
  have himg_closed : IsClosed img := by
    rw [himg_eq]
    exact isClosedMap_snd_of_compactSpace _ hG
  by_contra hnot
  push Not at hnot
  obtain ⟨y₀, hy₀⟩ := hnot
  let V : Set X := imgᶜ
  have hV_open : IsOpen V := himg_closed.isOpen_compl
  have hV_ne : V.Nonempty := ⟨y₀, by simp [V, img, hy₀]⟩
  obtain ⟨M, hM⟩ := hmix V V hV_open hV_ne hV_open hV_ne
  let n : ℕ := max M 1
  obtain ⟨w, hw_img, hw_V⟩ := hM n (le_max_left M 1)
  obtain ⟨u, _, hw_iter⟩ := mem_setValuedImageIter_iff.mp hw_img
  have hn1 : n = (n - 1) + 1 := by omega
  rw [hn1, mem_setValuedIter_succ_iff] at hw_iter
  obtain ⟨z, _, hwz⟩ := hw_iter
  exact hw_V (mem_iUnion.mpr ⟨z, hwz⟩)

private lemma exists_closed_deltaChain_coprime_pair {X : Type*} [MetricSpace X] [Nontrivial X]
    {F : X → Set X} (hFcl : IsNonemptyClosedValued F) (htt : SetValuedIsTotallyTransitive F)
    (x : X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Nat.Coprime a b ∧
      (∃ w : ℕ → X, w 0 = x ∧ w a = x ∧ IsSetValuedDeltaChain F δ a w) ∧
      (∃ w : ℕ → X, w 0 = x ∧ w b = x ∧ IsSetValuedDeltaChain F δ b w) := by
  obtain ⟨y₀, hy₀⟩ := exists_ne x
  have hdist_pos : 0 < dist y₀ x := dist_pos.mpr hy₀
  let r : ℝ := min (dist y₀ x / 3) (δ / 8)
  have hr_pos : 0 < r := lt_min (by linarith) (by linarith)
  have hr_le : r ≤ δ / 8 := min_le_right _ _
  let U₀ : Set X := {w : X | Metric.infDist w (F x) < δ / 2}
  have hU₀_open : IsOpen U₀ := isOpen_lt (Metric.continuous_infDist_pt (F x)) continuous_const
  obtain ⟨x', hx'⟩ := (hFcl x).1
  have hU₀_ne : U₀.Nonempty := ⟨x', by simpa [U₀, Metric.infDist_zero_of_mem hx'] using half_pos hδ⟩
  let V : Set X := Metric.ball y₀ r
  let V₀ : Set X := Metric.ball x r
  have hV_open : IsOpen V := Metric.isOpen_ball
  have hV₀_open : IsOpen V₀ := Metric.isOpen_ball
  have hV_ne : V.Nonempty := Metric.nonempty_ball.mpr hr_pos
  have hV₀_ne : V₀.Nonempty := Metric.nonempty_ball.mpr hr_pos
  have hdisj : Disjoint V V₀ := by
    rw [Set.disjoint_left]
    intro z hzV hzV₀
    rw [Metric.mem_ball] at hzV hzV₀
    have htri : dist y₀ x ≤ dist z y₀ + dist z x := dist_triangle_left y₀ x z
    have hr3 : r ≤ dist y₀ x / 3 := min_le_left _ _
    linarith
  have hloop : ∀ k ≥ 1, ∃ m : ℕ, 1 ≤ k * m + 1 ∧
      ∃ w : ℕ → X, w 0 = x ∧ w (k * m + 1) = x ∧ IsSetValuedDeltaChain F δ (k * m + 1) w := by
    intro k hk
    obtain ⟨m₁, y₁, hy₁_img, hy₁_V⟩ := htt k hk U₀ V hU₀_open hU₀_ne hV_open hV_ne
    obtain ⟨u₁_0, hu₁_0, hy₁_iter⟩ := mem_setValuedImageIter_iff.mp hy₁_img
    rw [setValuedIter_mul] at hy₁_iter
    obtain ⟨u₁, hu₁_start, hu₁_end, hu₁_orb⟩ := mem_setValuedIter_iff_exists_chain.mp hy₁_iter
    obtain ⟨m₂, x₂, hx₂_img, hx₂_V₀⟩ := htt k hk V V₀ hV_open hV_ne hV₀_open hV₀_ne
    obtain ⟨u₂_0, hu₂_0, hx₂_iter⟩ := mem_setValuedImageIter_iff.mp hx₂_img
    have hm₂_ne : m₂ ≠ 0 := by
      rintro rfl
      simp only [setValuedIter_zero, mem_singleton_iff] at hx₂_iter
      subst hx₂_iter
      exact Set.disjoint_left.mp hdisj hu₂_0 hx₂_V₀
    have hm₂_pos : 1 ≤ m₂ := Nat.pos_of_ne_zero hm₂_ne
    rw [setValuedIter_mul] at hx₂_iter
    obtain ⟨u₂, hu₂_start, hu₂_end, hu₂_orb⟩ := mem_setValuedIter_iff_exists_chain.mp hx₂_iter
    let A : ℕ := k * m₁
    let B : ℕ := k * m₂
    have hB1 : 1 ≤ B := Nat.mul_pos hk hm₂_pos
    let L : ℕ := A + B
    have hL_eq : L = k * (m₁ + m₂) := (Nat.mul_add k m₁ m₂).symm
    have hy₁_u₂ : dist y₁ (u₂ 0) < 2 * r := by
      have h1 : dist y₁ y₀ < r := Metric.mem_ball.mp hy₁_V
      have h2 : dist (u₂ 0) y₀ < r := by simpa [hu₂_start] using Metric.mem_ball.mp hu₂_0
      calc dist y₁ (u₂ 0)
          ≤ dist y₁ y₀ + dist (u₂ 0) y₀ := dist_triangle_right _ _ _
        _ < r + r := add_lt_add h1 h2
        _ = 2 * r := by ring
    have hxx₂ : dist x x₂ < r := by
      rw [dist_comm]
      exact Metric.mem_ball.mp hx₂_V₀
    let w : ℕ → X := fun i ↦
      if i = 0 then x else if i ≤ A then u₁ (i - 1) else if i ≤ L then u₂ (i - (A + 1)) else x
    refine ⟨m₁ + m₂, by omega, w, by simp [w], ?_, fun i hi ↦ ?_⟩
    · rw [← hL_eq]
      have h2 : ¬ L + 1 ≤ A := by omega
      have h3 : ¬ L + 1 ≤ L := by omega
      simp [w, h2, h3]
    · by_cases hi0 : i = 0
      · subst hi0
        have hw0 : w 0 = x := by simp [w]
        by_cases hA0 : A = 0
        · have hw1 : w 1 = u₂ 0 := by
            have hle : 1 ≤ L := by omega
            simp [w, hA0, hle]
          rw [hw0, hw1]
          have hy₁_eq : y₁ = u₁_0 := by
            rw [← hu₁_end]
            change u₁ A = u₁_0
            rw [hA0, hu₁_start]
          have hy₁_U₀ : Metric.infDist y₁ (F x) < δ / 2 := by
            rw [hy₁_eq]
            exact hu₁_0
          calc Metric.infDist (u₂ 0) (F x)
              ≤ dist (u₂ 0) y₁ + Metric.infDist y₁ (F x) :=
                infDist_le_dist_add_infDist (hFcl x).1 _ _
            _ = dist y₁ (u₂ 0) + Metric.infDist y₁ (F x) := by rw [dist_comm]
            _ < 2 * r + δ / 2 := add_lt_add hy₁_u₂ hy₁_U₀
            _ < δ := by linarith
        · have hw1 : w 1 = u₁_0 := by
            have hle : 1 ≤ A := by omega
            simp [w, hle, hu₁_start]
          rw [hw0, hw1]
          exact lt_trans hu₁_0 (half_lt_self hδ)
      · by_cases hiA : i < A
        · have hwi : w i = u₁ (i - 1) := by simp [w, hi0, hiA.le]
          have hwi1 : w (i + 1) = u₁ i := by
            have hle : i + 1 ≤ A := by omega
            have hsub : i + 1 - 1 = i := by omega
            simp [w, hle, hsub]
          rw [hwi, hwi1]
          have hstep : u₁ ((i - 1) + 1) ∈ F (u₁ (i - 1)) := hu₁_orb (i - 1) (by omega)
          have hidx : (i - 1) + 1 = i := by omega
          rw [hidx] at hstep
          rw [Metric.infDist_zero_of_mem hstep]
          exact hδ
        · by_cases hiA_eq : i = A
          · rw [hiA_eq]
            have hA_ne : A ≠ 0 := by omega
            have hwi : w A = u₁ (A - 1) := by simp [w, hA_ne]
            have hwi1 : w (A + 1) = u₂ 0 := by
              have hnot : ¬ A + 1 ≤ A := by omega
              have hle : A + 1 ≤ L := by omega
              simp [w, hnot, hle]
            rw [hwi, hwi1]
            have hstep : u₁ ((A - 1) + 1) ∈ F (u₁ (A - 1)) := hu₁_orb (A - 1) (by omega)
            have hidx : (A - 1) + 1 = A := by omega
            rw [hidx, hu₁_end] at hstep
            calc Metric.infDist (u₂ 0) (F (u₁ (A - 1)))
                ≤ dist (u₂ 0) y₁ := Metric.infDist_le_dist_of_mem hstep
              _ = dist y₁ (u₂ 0) := dist_comm _ _
              _ < 2 * r := hy₁_u₂
              _ < δ := by linarith
          · by_cases hiL : i < L
            · have hwi : w i = u₂ (i - (A + 1)) := by
                have hnot : ¬ i ≤ A := by omega
                simp [w, hi0, hnot, hiL.le]
              have hwi1 : w (i + 1) = u₂ ((i - (A + 1)) + 1) := by
                have hnot : ¬ i + 1 ≤ A := by omega
                have hle : i + 1 ≤ L := by omega
                have hsub : i + 1 - (A + 1) = (i - (A + 1)) + 1 := by omega
                simp [w, hnot, hle, hsub]
              rw [hwi, hwi1]
              have hstep : u₂ ((i - (A + 1)) + 1) ∈ F (u₂ (i - (A + 1))) :=
                hu₂_orb (i - (A + 1)) (by omega)
              rw [Metric.infDist_zero_of_mem hstep]
              exact hδ
            · have hieq : i = L := by omega
              rw [hieq]
              have hL_ne : L ≠ 0 := by omega
              have hwi : w L = u₂ (B - 1) := by
                have hnot : ¬ L ≤ A := by omega
                have hsub : L - (A + 1) = B - 1 := by omega
                simp [w, hL_ne, hnot, hsub]
              have hwi1 : w (L + 1) = x := by
                have hnot1 : ¬ L + 1 ≤ A := by omega
                have hnot2 : ¬ L + 1 ≤ L := by omega
                simp [w, hnot1, hnot2]
              rw [hwi, hwi1]
              have hstep : u₂ ((B - 1) + 1) ∈ F (u₂ (B - 1)) := hu₂_orb (B - 1) (by omega)
              have hidx : (B - 1) + 1 = B := by omega
              rw [hidx, hu₂_end] at hstep
              calc Metric.infDist x (F (u₂ (B - 1)))
                  ≤ dist x x₂ := Metric.infDist_le_dist_of_mem hstep
                _ < r := hxx₂
                _ < δ := by linarith
  obtain ⟨m₁, hp1, wp, hwp0, hwpp, hwp_chain⟩ := hloop 1 le_rfl
  let p : ℕ := 1 * m₁ + 1
  obtain ⟨m₂, hq1, wq, hwq0, hwqq, hwq_chain⟩ := hloop p hp1
  let q : ℕ := p * m₂ + 1
  have hcop : Nat.Coprime p q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd p q ∣ p := Nat.gcd_dvd_left p q
    have hd2 : Nat.gcd p q ∣ q := Nat.gcd_dvd_right p q
    have hd3 : Nat.gcd p q ∣ p * m₂ := dvd_mul_of_dvd_left hd1 m₂
    have hd4 : Nat.gcd p q ∣ 1 := (Nat.dvd_add_right hd3).mp hd2
    exact Nat.dvd_one.mp hd4
  exact ⟨p, q, hp1, hq1, hcop, ⟨wp, hwp0, hwpp, hwp_chain⟩, ⟨wq, hwq0, hwqq, hwq_chain⟩⟩

private lemma exists_deltaChain_between_of_totallyTransitive {X : Type*} [PseudoMetricSpace X]
    {F : X → Set X} (hFcl : IsNonemptyClosedValued F) (htt : SetValuedIsTotallyTransitive F)
    (x y : X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ≥ 1, ∃ w : ℕ → X, w 0 = x ∧ w r = y ∧ IsSetValuedDeltaChain F δ r w := by
  let U : Set X := {w : X | Metric.infDist w (F x) < δ / 2}
  have hU : IsOpen U := isOpen_lt (Metric.continuous_infDist_pt (F x)) continuous_const
  obtain ⟨x', hx'⟩ := (hFcl x).1
  have hUne : U.Nonempty := ⟨x', by simpa [U, Metric.infDist_zero_of_mem hx'] using half_pos hδ⟩
  let V : Set X := Metric.ball y (δ / 2)
  have hV : IsOpen V := Metric.isOpen_ball
  have hVne : V.Nonempty := Metric.nonempty_ball.mpr (half_pos hδ)
  obtain ⟨m, v, hv_img, hv_V⟩ := htt 1 le_rfl U V hU hUne hV hVne
  obtain ⟨u₀, hu₀, hv_iter⟩ := mem_setValuedImageIter_iff.mp hv_img
  rw [setValuedIter_mul, one_mul] at hv_iter
  obtain ⟨u, hu_start, hu_end, hu_orb⟩ := mem_setValuedIter_iff_exists_chain.mp hv_iter
  let w : ℕ → X := fun i ↦ if i = 0 then x else if i ≤ m then u (i - 1) else y
  refine ⟨m + 1, by omega, w, by simp [w], ?_, fun i hi ↦ ?_⟩
  · have h2 : ¬ m + 1 ≤ m := by omega
    simp [w, h2]
  · by_cases hi0 : i = 0
    · subst hi0
      have hw0 : w 0 = x := by simp [w]
      by_cases hm0 : m = 0
      · have hw1 : w 1 = y := by simp [w, hm0]
        rw [hw0, hw1]
        have hv_eq : v = u₀ := by rw [← hu_end, hm0, hu_start]
        have hv_U : Metric.infDist v (F x) < δ / 2 := by rw [hv_eq]; exact hu₀
        calc Metric.infDist y (F x)
            ≤ dist y v + Metric.infDist v (F x) := infDist_le_dist_add_infDist (hFcl x).1 _ _
          _ = dist v y + Metric.infDist v (F x) := by rw [dist_comm]
          _ < δ / 2 + δ / 2 := add_lt_add (Metric.mem_ball.mp hv_V) hv_U
          _ = δ := add_halves δ
      · have hw1 : w 1 = u₀ := by
          have hle : 1 ≤ m := by omega
          simp [w, hle, hu_start]
        rw [hw0, hw1]
        exact lt_trans hu₀ (half_lt_self hδ)
    · by_cases him : i < m
      · have hwi : w i = u (i - 1) := by simp [w, hi0, him.le]
        have hwi1 : w (i + 1) = u i := by
          have hle : i + 1 ≤ m := by omega
          have hsub : i + 1 - 1 = i := by omega
          simp [w, hle, hsub]
        rw [hwi, hwi1]
        have hstep : u ((i - 1) + 1) ∈ F (u (i - 1)) := hu_orb (i - 1) (by omega)
        have hidx : (i - 1) + 1 = i := by omega
        rw [hidx] at hstep
        rw [Metric.infDist_zero_of_mem hstep]
        exact hδ
      · have hieq : i = m := by omega
        rw [hieq]
        have hm_ne : m ≠ 0 := by omega
        have hwi : w m = u (m - 1) := by simp [w, hm_ne]
        have hwi1 : w (m + 1) = y := by
          have hnot : ¬ m + 1 ≤ m := by omega
          simp [w, hnot]
        rw [hwi, hwi1]
        have hstep : u ((m - 1) + 1) ∈ F (u (m - 1)) := hu_orb (m - 1) (by omega)
        have hidx : (m - 1) + 1 = m := by omega
        rw [hidx, hu_end] at hstep
        calc Metric.infDist y (F (u (m - 1)))
            ≤ dist y v := Metric.infDist_le_dist_of_mem hstep
          _ = dist v y := dist_comm _ _
          _ < δ / 2 := Metric.mem_ball.mp hv_V
          _ < δ := half_lt_self hδ

private lemma setValuedIsChainMixing_of_isTotallyTransitive {X : Type*} [MetricSpace X]
    {F : X → Set X} (hFcl : IsNonemptyClosedValued F)
    (htt : SetValuedIsTotallyTransitive F) :
    SetValuedIsChainMixing F := by
  intro x y δ hδ
  rcases subsingleton_or_nontrivial X with hsub | hnon
  · refine ⟨1, fun n hn _ ↦ ⟨fun _ ↦ x, rfl, Subsingleton.elim x y, fun i _ ↦ ?_⟩⟩
    obtain ⟨z, hz⟩ := (hFcl x).1
    have hzx : z = x := Subsingleton.elim z x
    rw [hzx] at hz
    rw [Metric.infDist_zero_of_mem hz]
    exact hδ
  · obtain ⟨a, b, ha1, hb1, hcop, hca, hcb⟩ :=
      exists_closed_deltaChain_coprime_pair hFcl htt x hδ
    let S : Set ℕ :=
      {k : ℕ | 1 ≤ k ∧ ∃ w : ℕ → X, w 0 = x ∧ w k = x ∧ IsSetValuedDeltaChain F δ k w}
    have hS_add : ∀ {u v : ℕ}, u ∈ S → v ∈ S → u + v ∈ S := by
      rintro u v ⟨hu1, wu, hwu0, hwuu, hwu⟩ ⟨hv1, wv, hwv0, hwvv, hwv⟩
      obtain ⟨h0, hend, hch⟩ := hwu.append hwv (hwuu.trans hwv0.symm)
      rw [hwu0] at h0
      rw [hwvv] at hend
      exact ⟨by omega, fun i ↦ if i ≤ u then wu i else wv (i - u), h0, hend, hch⟩
    have hS_ge : ∀ m ≥ a * b, m ∈ S :=
      exists_forall_ge_mem_of_coprime hS_add ⟨ha1, hca⟩ ⟨hb1, hcb⟩ ha1 hcop
    obtain ⟨r, hr1, wr, hwr0, hwry, hwr_chain⟩ :=
      exists_deltaChain_between_of_totallyTransitive hFcl htt x y hδ
    refine ⟨a * b + r, fun n hn _ ↦ ?_⟩
    have hm_ge : a * b ≤ n - r := by omega
    obtain ⟨_, wm, hwm0, hwmm, hwm_chain⟩ := hS_ge (n - r) hm_ge
    have hsum : (n - r) + r = n := by omega
    obtain ⟨w0, wn, hw_chain⟩ := hwm_chain.append hwr_chain (hwmm.trans hwr0.symm)
    rw [hwm0] at w0
    rw [hwry, hsum] at wn
    rw [hsum] at hw_chain
    exact ⟨fun i ↦ if i ≤ n - r then wm i else wr (i - (n - r)), w0, wn, hw_chain⟩

private lemma fin_b_mono {k M : ℕ} {a b : Fin k → ℕ} (hab : ∀ j : Fin k, a j ≤ b j)
    (hgap : ∀ (j : ℕ) (hj : j + 1 < k), b ⟨j, Nat.lt_of_succ_lt hj⟩ + M ≤ a ⟨j + 1, hj⟩) :
    ∀ (d : ℕ) (j : Fin k) (hm : j.1 + d < k), b j ≤ b ⟨j.1 + d, hm⟩
  | 0, j, hm => by
    have hj_eq : (⟨j.1 + 0, hm⟩ : Fin k) = j := Fin.ext (Nat.add_zero j.1)
    rw [hj_eq]
  | d + 1, j, hm => by
    have hj_next_lt : j.1 + 1 < k := by omega
    let j' : Fin k := ⟨j.1 + 1, hj_next_lt⟩
    have hstep1 : b j + M ≤ a j' := hgap j.1 hj_next_lt
    have hstep2 : a j' ≤ b j' := hab j'
    have hrec : b j' ≤ b ⟨j'.1 + d, by dsimp [j']; omega⟩ :=
      fin_b_mono hab hgap d j' (by dsimp [j']; omega)
    have hidx : (⟨j'.1 + d, by dsimp [j']; omega⟩ : Fin k) = ⟨j.1 + (d + 1), hm⟩ :=
      Fin.ext (by dsimp [j']; omega)
    rw [hidx] at hrec
    omega

private lemma setValuedHasSpecification_of_isTopologicallyMixing {X : Type*} [MetricSpace X]
    [CompactSpace X] {F : X → Set X} (hFcl : IsNonemptyClosedValued F)
    (hF : UpperHemicontinuous F) (hshad : SetValuedHasShadowing F)
    (hmix : SetValuedIsTopologicallyMixing F) :
    SetValuedHasSpecification F := by
  have hcm : SetValuedIsChainMixing F :=
    (setValuedIsTopologicallyMixing_iff_chainMixing hFcl hshad).mp hmix
  have hsurj : ∀ y : X, ∃ x : X, y ∈ F x := surjective_of_isTopologicallyMixing hFcl hF hmix
  intro ε hε
  obtain ⟨δ, hδ, hsh⟩ := hshad ε hε
  obtain ⟨C, hC⟩ := exists_finset_ball_cover (X := X) (half_pos hδ)
  choose N hN using fun p : X × X ↦ hcm p.1 p.2 (δ / 2) (half_pos hδ)
  let M : ℕ := max 2 ((C ×ˢ C).sup N) + 1
  have hM3 : 3 ≤ M := by omega
  refine ⟨M, fun k hk x hx a b hab hgap ↦ ?_⟩
  let jZero : Fin k := ⟨0, hk⟩
  obtain ⟨pre, hpre0⟩ := exists_mahavierLimit_seq_zero hsurj (x jZero 0)
  have hprefix : ∀ (r : ℕ) (hr : r < k),
      ∃ w : ℕ → X,
        w (b ⟨r, hr⟩) = x ⟨r, hr⟩ (b ⟨r, hr⟩ - a ⟨r, hr⟩) ∧
        IsSetValuedDeltaChain F δ (b ⟨r, hr⟩) w ∧
        ∀ (j : Fin k), j.1 ≤ r → ∀ i : ℕ, a j ≤ i → i ≤ b j → w i = x j (i - a j) := by
    intro r
    induction r with
    | zero =>
      intro hr
      let w0 : ℕ → X := fun i ↦ if i ≤ a jZero then pre.seq (a jZero - i) else x jZero (i - a jZero)
      have hw0_end : w0 (b jZero) = x jZero (b jZero - a jZero) := by
        by_cases heq : b jZero = a jZero
        · simp [w0, heq, hpre0]
        · have hnot : ¬ b jZero ≤ a jZero := by have := hab jZero; omega
          simp [w0, hnot]
      refine ⟨w0, hw0_end, fun i hi ↦ ?_, fun j hj i hai hbi ↦ ?_⟩
      · by_cases hia : i < a jZero
        · have hwi : w0 i = pre.seq (a jZero - i) :=
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hia.le))
          have hwi1 : w0 (i + 1) = pre.seq (a jZero - (i + 1)) :=
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Nat.succ_le_of_lt hia)))
          rw [hwi, hwi1]
          have hidx : a jZero - i = (a jZero - (i + 1)) + 1 := by omega
          rw [hidx, Metric.infDist_zero_of_mem (pre.mem (a jZero - (i + 1)))]
          exact hδ
        · have hwi : w0 i = x jZero (i - a jZero) := by
            by_cases heq : i = a jZero
            · rw [heq]
              have hif : w0 (a jZero) = pre.seq (a jZero - a jZero) :=
                ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl))
              simp [hif, hpre0]
            · exact ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))
          have hwi1 : w0 (i + 1) = x jZero ((i - a jZero) + 1) := by
            have hif : w0 (i + 1) = x jZero (i + 1 - a jZero) :=
              ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))
            rw [hif, show i + 1 - a jZero = (i - a jZero) + 1 by omega]
          rw [hwi, hwi1, Metric.infDist_zero_of_mem (hx jZero (i - a jZero))]
          exact hδ
      · have hj0 : j = jZero := Fin.ext (Nat.eq_zero_of_le_zero hj)
        subst hj0
        by_cases heq : i = a jZero
        · subst heq
          simp [w0, hpre0]
        · have hnot : ¬ i ≤ a jZero := by omega
          simp [w0, hnot]
    | succ r ih =>
      intro hr1
      have hr0 : r < k := Nat.lt_of_succ_lt hr1
      let j₀ : Fin k := ⟨r, hr0⟩
      let j₁ : Fin k := ⟨r + 1, hr1⟩
      obtain ⟨w₀, hw₀_end, hw₀_chain, hw₀_agree⟩ := ih hr0
      let gLen : ℕ := a j₁ - b j₀
      let sLen : ℕ := b j₁ - a j₁
      have hg_ge : M ≤ gLen := by
        have hg := hgap r hr1
        change b j₀ + M ≤ a j₁ at hg
        omega
      have htot : b j₀ + (gLen + sLen) = b j₁ := by
        have h1 : b j₀ + gLen = a j₁ := by
          have hg := hgap r hr1
          change b j₀ + M ≤ a j₁ at hg
          omega
        have h2 := hab j₁
        omega
      obtain ⟨y_end, hy_end⟩ := (hFcl (x j₀ (b j₀ - a j₀))).1
      obtain ⟨u, huC, hu_ball⟩ := hC y_end
      obtain ⟨v, hvC, hv_ball⟩ := hC (x j₁ 0)
      have hN_le : N (u, v) ≤ gLen - 1 := by
        have hmem : (u, v) ∈ C ×ˢ C := Finset.mem_product.mpr ⟨huC, hvC⟩
        have hsup : N (u, v) ≤ (C ×ˢ C).sup N := Finset.le_sup hmem
        omega
      obtain ⟨br, hbr0, hbr_end, hbr_chain⟩ := hN (u, v) (gLen - 1) hN_le (by omega)
      let seg : ℕ → X := fun t ↦
        if t = 0 then x j₀ (b j₀ - a j₀) else if t < gLen then br (t - 1) else x j₁ (t - gLen)
      have hseg0 : seg 0 = x j₀ (b j₀ - a j₀) := by simp [seg]
      have hseg_end : seg (gLen + sLen) = x j₁ (b j₁ - a j₁) := by
        dsimp only [seg]
        rw [ite_eq_right (by omega), ite_eq_right (by omega),
          show gLen + sLen - gLen = b j₁ - a j₁ by omega]
      have hseg_chain : IsSetValuedDeltaChain F δ (gLen + sLen) seg := by
        intro t ht
        by_cases ht0 : t = 0
        · subst ht0
          have hs0 : seg 0 = x j₀ (b j₀ - a j₀) := by simp [seg]
          have hs1 : seg 1 = u := by
            have hlt : 1 < gLen := by omega
            simp [seg, hlt, hbr0]
          rw [hs0, hs1]
          calc Metric.infDist u (F (x j₀ (b j₀ - a j₀)))
              ≤ dist u y_end := Metric.infDist_le_dist_of_mem hy_end
            _ = dist y_end u := dist_comm _ _
            _ < δ / 2 := Metric.mem_ball.mp hu_ball
            _ < δ := half_lt_self hδ
        · by_cases htg1 : t < gLen - 1
          · have hst : seg t = br (t - 1) := by
              have hlt : t < gLen := by omega
              simp [seg, ht0, hlt]
            have hst1 : seg (t + 1) = br t := by
              have hlt : t + 1 < gLen := by omega
              have hsub : t + 1 - 1 = t := by omega
              simp [seg, hlt, hsub]
            rw [hst, hst1]
            have hstep := hbr_chain (t - 1) (by omega)
            have hidx : (t - 1) + 1 = t := by omega
            rw [hidx] at hstep
            exact lt_trans hstep (half_lt_self hδ)
          · by_cases htg_eq : t = gLen - 1
            · rw [htg_eq]
              have ht_ne : gLen - 1 ≠ 0 := by omega
              have hst : seg (gLen - 1) = br (gLen - 2) := by
                have hlt : gLen - 1 < gLen := by omega
                have hsub : gLen - 1 - 1 = gLen - 2 := by omega
                simp [seg, ht_ne, hlt, hsub]
              have hst1 : seg ((gLen - 1) + 1) = x j₁ 0 := by
                have hnot : ¬ (gLen - 1) + 1 < gLen := by omega
                have hsub : (gLen - 1) + 1 - gLen = 0 := by omega
                simp [seg, hnot, hsub]
              rw [hst, hst1]
              have hstep := hbr_chain (gLen - 2) (by omega)
              have hidx : (gLen - 2) + 1 = gLen - 1 := by omega
              rw [hidx, hbr_end] at hstep
              calc Metric.infDist (x j₁ 0) (F (br (gLen - 2)))
                  ≤ dist (x j₁ 0) v + Metric.infDist v (F (br (gLen - 2))) :=
                    infDist_le_dist_add_infDist (hFcl (br (gLen - 2))).1 _ _
                _ < δ / 2 + δ / 2 := add_lt_add (Metric.mem_ball.mp hv_ball) hstep
                _ = δ := add_halves δ
            · have hst : seg t = x j₁ (t - gLen) := by
                have hnot : ¬ t < gLen := by omega
                simp [seg, ht0, hnot]
              have hst1 : seg (t + 1) = x j₁ ((t - gLen) + 1) := by
                have hnot : ¬ t + 1 < gLen := by omega
                have hsub : t + 1 - gLen = (t - gLen) + 1 := by omega
                simp [seg, hnot, hsub]
              rw [hst, hst1, Metric.infDist_zero_of_mem (hx j₁ (t - gLen))]
              exact hδ
      obtain ⟨_, hw_end, hw_chain⟩ :=
        hw₀_chain.append hseg_chain (hw₀_end.trans hseg0.symm)
      rw [htot, hseg_end] at hw_end
      rw [htot] at hw_chain
      let w : ℕ → X := fun i ↦ if i ≤ b j₀ then w₀ i else seg (i - b j₀)
      refine ⟨w, hw_end, hw_chain, fun j hj i hai hbi ↦ ?_⟩
      by_cases hjr : j.1 ≤ r
      · have hb_le : b j ≤ b j₀ := by
          have hm : j.1 + (r - j.1) < k := by omega
          have hmon := fin_b_mono hab hgap (r - j.1) j hm
          have hidx : (⟨j.1 + (r - j.1), hm⟩ : Fin k) = j₀ := Fin.ext (by dsimp [j₀]; omega)
          rwa [hidx] at hmon
        have hle_b : i ≤ b j₀ := le_trans hbi hb_le
        have hwi : w i = w₀ i := ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle_b))
        rw [hwi]
        exact hw₀_agree j hjr i hai hbi
      · have hj_eq : j = j₁ := Fin.ext (by dsimp [j₁]; omega)
        rw [hj_eq] at hai hbi ⊢
        have hnot : ¬ i ≤ b j₀ := by omega
        have hwi : w i = seg (i - b j₀) := ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))
        have hne0 : i - b j₀ ≠ 0 := by omega
        have hnot_lt : ¬ i - b j₀ < gLen := by omega
        have hsub : i - b j₀ - gLen = i - a j₁ := by omega
        rw [hwi]
        simp [seg, hne0, hnot_lt, hsub]
  let jLast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  obtain ⟨w, _, hw_chain, hw_agree⟩ := hprefix (k - 1) (Nat.sub_lt hk Nat.zero_lt_one)
  choose g hg using fun u : X ↦ (hFcl u).1
  let wExt : ℕ → X := mixExtendOrbit g (b jLast) w
  have hw_po : IsSetValuedDeltaPseudoOrbit F δ wExt := by
    intro i
    by_cases hi : i < b jLast
    · change Metric.infDist (mixExtendOrbit g (b jLast) w (i + 1))
        (F (mixExtendOrbit g (b jLast) w i)) < δ
      rw [mixExtendOrbit_eq_of_le g (b jLast) w hi.le,
        mixExtendOrbit_eq_of_le g (b jLast) w (Nat.succ_le_of_lt hi)]
      exact hw_chain i hi
    · have hmem : wExt (i + 1) ∈ F (wExt i) := by
        change (if i < b jLast then w (i + 1) else g (mixExtendOrbit g (b jLast) w i)) ∈
          F (mixExtendOrbit g (b jLast) w i)
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hi h))]
        exact hg (mixExtendOrbit g (b jLast) w i)
      rw [Metric.infDist_zero_of_mem hmem]
      exact hδ
  obtain ⟨z, hz_orb, hz_dist⟩ := hsh wExt hw_po
  refine ⟨z, hz_orb, fun j i hai hbi ↦ ?_⟩
  have hle_last : i ≤ b jLast := by
    have hj_le : j.1 ≤ k - 1 := show j.1 ≤ k - 1 by omega
    have hm : j.1 + ((k - 1) - j.1) < k := by omega
    have hb_le : b j ≤ b jLast := by
      have hmon := fin_b_mono hab hgap ((k - 1) - j.1) j hm
      have hidx : (⟨j.1 + ((k - 1) - j.1), hm⟩ : Fin k) = jLast :=
        Fin.ext (by dsimp [jLast]; omega)
      rwa [hidx] at hmon
    exact le_trans hbi hb_le
  have hw_eq : wExt i = x j (i - a j) := by
    change mixExtendOrbit g (b jLast) w i = x j (i - a j)
    rw [mixExtendOrbit_eq_of_le g (b jLast) w hle_last]
    exact hw_agree j (show j.1 ≤ k - 1 by omega) i hai hbi
  rw [← hw_eq]
  exact hz_dist i

/-- Corollary 4.2 (`arXiv:2607.17325`, Section 4): for a nonempty closed-valued upper
hemicontinuous set-valued map `F : X → 2^X` on a compact metric space `X` with the shadowing
property, total transitivity, weak mixing, topological mixing, the specification property, and
chain mixing are all equivalent. -/
theorem mixing_equivalence_tfae {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : X → Set X} (hFcl : IsNonemptyClosedValued F) (hF : UpperHemicontinuous F)
    (hshad : SetValuedHasShadowing F) :
    List.TFAE [
      SetValuedIsTotallyTransitive F,
      SetValuedIsWeaklyMixing F,
      SetValuedIsTopologicallyMixing F,
      SetValuedHasSpecification F,
      SetValuedIsChainMixing F
    ] := by
  tfae_have 1 → 5 := setValuedIsChainMixing_of_isTotallyTransitive hFcl
  tfae_have 5 ↔ 3 := (setValuedIsTopologicallyMixing_iff_chainMixing hFcl hshad).symm
  tfae_have 3 → 4 := setValuedHasSpecification_of_isTopologicallyMixing hFcl hF hshad
  tfae_have 4 → 3 := setValuedIsTopologicallyMixing_of_hasSpecification hFcl
  tfae_have 3 → 2 := setValuedIsWeaklyMixing_of_isTopologicallyMixing
  tfae_have 2 → 1 := setValuedIsTotallyTransitive_of_isWeaklyMixing
  tfae_finish

end CorollaryMixingEquivalence

end Papers.arxiv_2607_17325
