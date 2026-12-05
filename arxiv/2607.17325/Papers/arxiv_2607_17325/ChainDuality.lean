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

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat

/-!
# Chain Transitivity and Chain Mixing Duality Between a Set-Valued Map and Its Inverse

Formalization of Proposition 4.3(4)–(5) of Zhao and Wang (`arXiv:2607.17325`),
proving unconditionally under standard Lean axioms (without lower hemicontinuity assumptions) that
for a surjective upper hemicontinuous set-valued map $F : X \to 2^X$ on a compact metric space $X$,
$F$ is chain transitive (resp. chain mixing) if and only if $\underleftarrow{F}$ is chain
transitive (resp. chain mixing).

## Main declarations

- `setValuedIsChainTransitive_iff_invSetValued`: unconditional equivalence of chain transitivity for
  `F` and `invSetValued F` (`\label{prop1}`(4)).
- `setValuedIsChainMixing_iff_invSetValued`: unconditional equivalence of chain mixing for `F` and
  `invSetValued F` (`\label{prop1}`(5)).

## Source correspondence

Corresponds to `arxiv.tex`, Section 4:
- Proposition 4.3(4): `setValuedIsChainTransitive_iff_invSetValued`.
- Proposition 4.3(5): `setValuedIsChainMixing_iff_invSetValued`.
-/

public section

namespace Papers.arxiv_2607_17325

open Filter Set Topology

/-! ### Reachability openness and additive period helpers -/

section Helpers

/-- For any nonempty-valued map `G` on a pseudometric space and `n ≥ 1`, the set of points
reachable from `x` by an `n`-step `δ`-chain of `G` is open. -/
private lemma isOpen_deltaChainReachable {X : Type*} [PseudoMetricSpace X] {G : X → Set X}
    (hne : ∀ a : X, (G a).Nonempty) (x : X) {δ : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    IsOpen {z : X | ∃ w : ℕ → X, w 0 = x ∧ w n = z ∧ IsSetValuedDeltaChain G δ n w} := by
  rw [Metric.isOpen_iff]
  rintro z ⟨w, hw0, hwn, hw_chain⟩
  let i : ℕ := n - 1
  have hi : i < n := by omega
  have hi1 : i + 1 = n := by omega
  have hlt : Metric.infDist z (G (w i)) < δ := by
    simpa only [hi1, hwn] using hw_chain i hi
  let r : ℝ := δ - Metric.infDist z (G (w i))
  have hr : 0 < r := sub_pos.mpr hlt
  refine ⟨r, hr, fun z' hz' ↦ ?_⟩
  refine ⟨fun j ↦ if j = n then z' else w j, ?_, ?_, fun j hj ↦ ?_⟩
  · have hne0 : (0 : ℕ) ≠ n := by omega
    simp [hne0, hw0]
  · simp
  · by_cases hj1 : j + 1 < n
    · have hne_j : j ≠ n := by omega
      have hne_j1 : j + 1 ≠ n := by omega
      simp only [ite_eq_right hne_j, ite_eq_right hne_j1]
      exact hw_chain j hj
    · have hjeq : j = i := by omega
      subst hjeq
      have hne_i : i ≠ n := by omega
      dsimp only
      rw [ite_eq_right hne_i, ite_eq_left hi1]
      have htri := infDist_le_dist_add_infDist (hne (w i)) z' z
      have hz'_dist : dist z' z < r := Metric.mem_ball.mp hz'
      linarith

private lemma coprime_add_mul_one {a k : ℕ} : Nat.Coprime a (k * a + 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd1 : Nat.gcd a (k * a + 1) ∣ a := Nat.gcd_dvd_left a (k * a + 1)
  have hd2 : Nat.gcd a (k * a + 1) ∣ k * a + 1 := Nat.gcd_dvd_right a (k * a + 1)
  have hd3 : Nat.gcd a (k * a + 1) ∣ k * a := dvd_mul_of_dvd_right hd1 k
  exact Nat.dvd_one.mp ((Nat.dvd_add_right hd3).mp hd2)

private lemma exists_forall_ge_mul_gcd_mem {S : Set ℕ}
    (hS_pos : ∀ m ∈ S, 1 ≤ m) (hS_add : ∀ {u v : ℕ}, u ∈ S → v ∈ S → u + v ∈ S) :
    ∀ A : Finset ℕ, A.Nonempty → (∀ a ∈ A, a ∈ S) →
      1 ≤ A.gcd id ∧ ∃ K : ℕ, ∀ t ≥ K, 1 ≤ t → t * A.gcd id ∈ S := by
  classical
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro hne _
    exact False.elim (Finset.not_nonempty_empty hne)
  | insert a B haB ih =>
    intro _ hsub
    have haS : a ∈ S := hsub a (Finset.mem_insert_self a B)
    have ha1 : 1 ≤ a := hS_pos a haS
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · have hgcd : (insert a (∅ : Finset ℕ)).gcd id = a := by simp
      rw [hgcd]
      have hmul_a : ∀ t : ℕ, 1 ≤ t → t * a ∈ S := by
        intro t ht1
        induction t with
        | zero => omega
        | succ t iht =>
          rcases Nat.eq_zero_or_pos t with rfl | htpos
          · simpa using haS
          · rw [Nat.succ_mul]
            exact hS_add (iht (Nat.succ_le_of_lt htpos)) haS
      exact ⟨ha1, 1, fun t _ ht1 ↦ hmul_a t ht1⟩
    · have hBsub : ∀ b ∈ B, b ∈ S := fun b hb ↦ hsub b (Finset.mem_insert_of_mem hb)
      obtain ⟨hg1, K₁, hK₁⟩ := ih hBne hBsub
      let g₁ : ℕ := B.gcd id
      have hg₁_pos : 1 ≤ g₁ := hg1
      let g : ℕ := (insert a B).gcd id
      have hg_eq : g = Nat.gcd a g₁ := by
        dsimp only [g, g₁]
        rw [Finset.gcd_insert]
        rfl
      have hg_pos : 1 ≤ g := by
        rw [hg_eq]
        exact Nat.gcd_pos_of_pos_left g₁ ha1
      let S' : Set ℕ := {t : ℕ | 1 ≤ t ∧ t * g ∈ S}
      have hS'_add : ∀ {u v : ℕ}, u ∈ S' → v ∈ S' → u + v ∈ S' := by
        rintro u v ⟨hu1, huS⟩ ⟨hv1, hvS⟩
        refine ⟨by omega, ?_⟩
        rw [Nat.add_mul]
        exact hS_add huS hvS
      let a' : ℕ := a / g
      let g₁' : ℕ := g₁ / g
      have hga : g ∣ a := by
        rw [hg_eq]
        exact Nat.gcd_dvd_left a g₁
      have hgg₁ : g ∣ g₁ := by
        rw [hg_eq]
        exact Nat.gcd_dvd_right a g₁
      have ha'_mul : a' * g = a := Nat.div_mul_cancel hga
      have hg₁'_mul : g₁' * g = g₁ := Nat.div_mul_cancel hgg₁
      have ha'1 : 1 ≤ a' := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, zero_mul] at ha'_mul
        omega
      have hg₁'1 : 1 ≤ g₁' := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, zero_mul] at hg₁'_mul
        omega
      have hcop_ag : Nat.Coprime a' g₁' := by
        have h := Nat.coprime_div_gcd_div_gcd (m := a) (n := g₁) (by omega : 0 < Nat.gcd a g₁)
        simpa only [a', g₁', hg_eq] using h
      let t₀ : ℕ := max K₁ 1 * a' + 1
      have ht₀_ge : K₁ ≤ t₀ := by
        have h1 : K₁ ≤ max K₁ 1 := le_max_left K₁ 1
        have h2 : max K₁ 1 ≤ max K₁ 1 * a' := Nat.le_mul_of_pos_right _ ha'1
        omega
      have ht₀_1 : 1 ≤ t₀ := by omega
      let b' : ℕ := t₀ * g₁'
      have hb'1 : 1 ≤ b' := Nat.mul_pos ht₀_1 hg₁'1
      have ha'S' : a' ∈ S' := ⟨ha'1, ha'_mul ▸ haS⟩
      have hb'S' : b' ∈ S' := by
        refine ⟨hb'1, ?_⟩
        have hmul_g : b' * g = t₀ * g₁ := by
          calc b' * g = t₀ * (g₁' * g) := by dsimp only [b']; ring
            _ = t₀ * g₁ := by rw [hg₁'_mul]
        rw [hmul_g]
        exact hK₁ t₀ ht₀_ge ht₀_1
      have hcop_at : Nat.Coprime a' t₀ := coprime_add_mul_one
      have hcop_ab : Nat.Coprime a' b' := hcop_at.mul_right hcop_ag
      have hge := exists_forall_ge_mem_of_coprime hS'_add ha'S' hb'S' ha'1 hcop_ab
      exact ⟨hg_pos, a' * b', fun t ht _ ↦ (hge t ht).2⟩

/-- Minimal-period decomposition for any nonempty additive subsemigroup `S ⊆ ℕ \ {0}`. -/
private lemma exists_period_of_add_closed {S : Set ℕ}
    (hS_pos : ∀ m ∈ S, 1 ≤ m) (hS_add : ∀ {u v : ℕ}, u ∈ S → v ∈ S → u + v ∈ S)
    (hS_ne : S.Nonempty) :
    ∃ p ≥ 1, ∃ K : ℕ, (∀ m ∈ S, p ∣ m) ∧ ∀ t ≥ K, 1 ≤ t → t * p ∈ S := by
  classical
  let GSet : Set ℕ := {p : ℕ | ∃ A : Finset ℕ, A.Nonempty ∧ (∀ a ∈ A, a ∈ S) ∧ p = A.gcd id}
  have hG_ex : ∃ p : ℕ, p ∈ GSet := by
    obtain ⟨m₀, hm₀⟩ := hS_ne
    refine ⟨m₀, {m₀}, Finset.singleton_nonempty m₀, fun a ha ↦ ?_, by simp⟩
    rw [Finset.mem_singleton] at ha
    exact ha ▸ hm₀
  let p : ℕ := Nat.find hG_ex
  obtain ⟨A₀, hA₀_ne, hA₀_sub, hp_eq⟩ := Nat.find_spec hG_ex
  obtain ⟨hp_pos, K, hK⟩ := exists_forall_ge_mul_gcd_mem hS_pos hS_add A₀ hA₀_ne hA₀_sub
  rw [← hp_eq] at hp_pos hK
  refine ⟨p, hp_pos, K, fun m hm ↦ ?_, hK⟩
  let A₁ : Finset ℕ := insert m A₀
  have hA₁_ne : A₁.Nonempty := Finset.insert_nonempty m A₀
  have hA₁_sub : ∀ a ∈ A₁, a ∈ S := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha₀
    · exact hm
    · exact hA₀_sub a ha₀
  let q : ℕ := A₁.gcd id
  have hqG : q ∈ GSet := ⟨A₁, hA₁_ne, hA₁_sub, rfl⟩
  have hp_le_q : p ≤ q := Nat.find_min' hG_ex hqG
  have hq_eq : q = Nat.gcd m p := by
    dsimp only [q, A₁]
    rw [Finset.gcd_insert, id_eq, ← hp_eq]
    rfl
  have hq_dvd_p : q ∣ p := hq_eq ▸ Nat.gcd_dvd_right m p
  have hq_le_p : q ≤ p := Nat.le_of_dvd hp_pos hq_dvd_p
  have hqp : q = p := le_antisymm hq_le_p hp_le_q
  rw [← hqp, hq_eq]
  exact Nat.gcd_dvd_left m p

end Helpers

/-! ### Proposition 4.3(4): Unconditional chain transitivity duality -/

section ChainTransitivityDuality

/-- One-way transfer of chain transitivity from `F` to `invSetValued F` without lower
hemicontinuity (`\label{prop1}`(4)). -/
private lemma setValuedIsChainTransitive_invSetValued {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : X → Set X} (hFcl : IsNonemptyClosedValued F) (hF : UpperHemicontinuous F)
    (hsurj : ∀ x : X, ∃ y : X, x ∈ F y) (hF_ct : SetValuedIsChainTransitive F) :
    SetValuedIsChainTransitive (invSetValued F) := by
  by_contra hnot
  have hex : ∃ x y : X, ∃ δ > 0,
      ¬ ∃ k ≥ 1, ∃ w : ℕ → X, w 0 = x ∧ w k = y ∧
        IsSetValuedDeltaChain (invSetValued F) δ k w := by
    by_contra hall
    push Not at hall
    exact hnot fun x y δ hδ ↦ hall x y δ hδ
  obtain ⟨x, y, δ, hδ, hno⟩ := hex
  let G : X → Set X := invSetValued F
  have hG_ne : ∀ a : X, (G a).Nonempty := hsurj
  let U : Set X :=
    {z : X | ∃ k ≥ 1, ∃ w : ℕ → X, w 0 = x ∧ w k = z ∧ IsSetValuedDeltaChain G δ k w}
  have hU_open : IsOpen U := by
    have heq : U = ⋃ k ∈ {k : ℕ | 1 ≤ k},
        {z : X | ∃ w : ℕ → X, w 0 = x ∧ w k = z ∧ IsSetValuedDeltaChain G δ k w} := by
      ext z
      simp [U]
    rw [heq]
    exact isOpen_biUnion fun k hk ↦ isOpen_deltaChainReachable hG_ne x hk
  have hyU : y ∈ Uᶜ := by
    rintro ⟨k, hk, w, hw0, hwk, hwc⟩
    exact hno ⟨k, hk, w, hw0, hwk, hwc⟩
  have hUc_ne : Uᶜ.Nonempty := ⟨y, hyU⟩
  obtain ⟨u₀, hu₀⟩ := hG_ne x
  have hball_u₀ : Metric.ball u₀ δ ⊆ U := by
    intro z' hz'
    let w : ℕ → X := fun j ↦ if j = 0 then x else z'
    refine ⟨1, le_rfl, w, rfl, rfl, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    calc Metric.infDist (w 1) (G (w 0))
        ≤ dist z' u₀ := Metric.infDist_le_dist_of_mem hu₀
      _ < δ := Metric.mem_ball.mp hz'
  have hU_step : ∀ u ∈ U, ∀ v ∈ G u, Metric.ball v δ ⊆ U := by
    rintro u ⟨k, hk, w, hw0, hwk, hwc⟩ v hv z' hz'
    let w' : ℕ → X := fun j ↦ if j ≤ k then w j else z'
    refine ⟨k + 1, by omega, w', by simp [w', hw0], by simp [w'], fun j hj ↦ ?_⟩
    by_cases hjk : j < k
    · have hwj : w' j = w j := ite_eq_left hjk.le
      have hwj1 : w' (j + 1) = w (j + 1) := ite_eq_left (Nat.succ_le_of_lt hjk)
      rw [hwj, hwj1]
      exact hwc j hjk
    · have hjeq : j = k := by omega
      subst hjeq
      have hwj : w' j = u := by simpa [w'] using hwk
      have hwj1 : w' (j + 1) = z' := ite_eq_right (Nat.not_succ_le_self j)
      rw [hwj, hwj1]
      exact lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hv) (Metric.mem_ball.mp hz')
  let W : Set X := {z : X | δ / 2 < Metric.infDist z Uᶜ}
  have hW_open : IsOpen W := isOpen_lt continuous_const (Metric.continuous_infDist_pt Uᶜ)
  have hu₀W : u₀ ∈ W := by
    have hle : δ ≤ Metric.infDist u₀ Uᶜ := by
      refine (Metric.le_infDist hUc_ne).mpr fun c hc ↦ ?_
      by_contra hlt
      push Not at hlt
      exact hc (hball_u₀ (Metric.mem_ball_comm.mp hlt))
    exact lt_of_lt_of_le (half_lt_self hδ) hle
  let K : Set X := closure W
  have hK_closed : IsClosed K := isClosed_closure
  have hK_ne : K.Nonempty := ⟨u₀, subset_closure hu₀W⟩
  have hK_sub_U : K ⊆ U := by
    have hW_sub : W ⊆ {z : X | δ / 2 ≤ Metric.infDist z Uᶜ} := fun _ hz ↦
      le_of_lt (show δ / 2 < Metric.infDist _ Uᶜ from hz)
    have hcl : IsClosed {z : X | δ / 2 ≤ Metric.infDist z Uᶜ} :=
      isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ)
    intro z hz
    have hle : δ / 2 ≤ Metric.infDist z Uᶜ := closure_minimal hW_sub hcl hz
    by_contra hzU
    have h0 : Metric.infDist z Uᶜ = 0 := Metric.infDist_zero_of_mem hzU
    rw [h0] at hle
    linarith [half_pos hδ]
  have hG_KW : ∀ z ∈ K, G z ⊆ W := by
    intro z hzK v hvG
    have hball : Metric.ball v δ ⊆ U := hU_step z (hK_sub_U hzK) v hvG
    have hle : δ ≤ Metric.infDist v Uᶜ := by
      refine (Metric.le_infDist hUc_ne).mpr fun c hc ↦ ?_
      by_contra hlt
      push Not at hlt
      exact hc (hball (Metric.mem_ball_comm.mp hlt))
    exact lt_of_lt_of_le (half_lt_self hδ) hle
  let V : Set X := Kᶜ
  have hyV : y ∈ V := fun hyK ↦ hyU (hK_sub_U hyK)
  have hclosV_sub_Wc : closure V ⊆ Wᶜ :=
    closure_minimal (fun _ hzV hzW ↦ hzV (subset_closure hzW)) hW_open.isClosed_compl
  have hF_closV : ∀ q ∈ closure V, F q ⊆ V := by
    intro q hq p hpF hpK
    have hqW : q ∈ W := hG_KW p hpK (mem_invSetValued_iff.mpr hpF)
    exact hclosV_sub_Wc hq hqW
  have hGraph : HasClosedGraph F := hasClosedGraph_of_upperHemicontinuous hF fun a ↦ (hFcl a).2
  let S : Set (X × X) := {pair : X × X | pair.2 ∈ F pair.1} ∩ (closure V ×ˢ Set.univ)
  have hS_closed : IsClosed S := hGraph.inter (isClosed_closure.prod isClosed_univ)
  let A : Set X := Prod.snd '' S
  have hA_comp : IsCompact A := hS_closed.isCompact.image continuous_snd
  obtain ⟨a₀, ha₀⟩ := (hFcl y).1
  have hA_ne : A.Nonempty := ⟨a₀, (y, a₀), ⟨ha₀, subset_closure hyV, mem_univ _⟩, rfl⟩
  have hA_sub_V : A ⊆ V := by
    rintro a ⟨⟨q, a'⟩, ⟨ha'F, hq, _⟩, rfl⟩
    exact hF_closV q hq ha'F
  obtain ⟨a_min, ha_min_mem, ha_min⟩ :=
    hA_comp.exists_isMinOn hA_ne (Metric.continuous_infDist_pt K).continuousOn
  let η : ℝ := Metric.infDist a_min K
  have hη : 0 < η := (hK_closed.notMem_iff_infDist_pos hK_ne).mp (hA_sub_V ha_min_mem)
  obtain ⟨k, hk, w, hw0, hwk, hw_chain⟩ := hF_ct y u₀ η hη
  have hwV : ∀ i ≤ k, w i ∈ V := by
    intro i hi
    induction i with
    | zero => simpa [hw0] using hyV
    | succ i ih =>
      have hiV : w i ∈ V := ih (Nat.le_of_succ_le hi)
      have hinf := hw_chain i (Nat.lt_of_succ_le hi)
      obtain ⟨a, haF, hdist⟩ := (Metric.infDist_lt_iff (hFcl (w i)).1).mp hinf
      have haA : a ∈ A := ⟨(w i, a), ⟨haF, subset_closure hiV, mem_univ _⟩, rfl⟩
      have hη_le : η ≤ Metric.infDist a K := ha_min haA
      intro hwK
      have hle := Metric.infDist_le_dist_of_mem (x := a) hwK
      rw [dist_comm] at hdist
      linarith
  exact hwV k le_rfl (hwk ▸ subset_closure hu₀W)

/-- Proposition 4.3(4): for a surjective upper hemicontinuous set-valued map
`F : X → 2^X` on a compact metric space `X`, `F` is chain transitive if and only if
`invSetValued F` is chain transitive (holds unconditionally without lower hemicontinuity). -/
theorem setValuedIsChainTransitive_iff_invSetValued {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : X → Set X} (hFcl : IsNonemptyClosedValued F) (hF : UpperHemicontinuous F)
    (hsurj : ∀ x : X, ∃ y : X, x ∈ F y) :
    SetValuedIsChainTransitive F ↔ SetValuedIsChainTransitive (invSetValued F) := by
  have hGraph : HasClosedGraph F := hasClosedGraph_of_upperHemicontinuous hF fun x ↦ (hFcl x).2
  have hInvCl : IsNonemptyClosedValued (invSetValued F) :=
    isNonemptyClosedValued_invSetValued hGraph hsurj
  have hInvUHC : UpperHemicontinuous (invSetValued F) := upperHemicontinuous_invSetValued hGraph
  have hInvSurj : ∀ x : X, ∃ y : X, x ∈ invSetValued F y := fun x ↦ (hFcl x).1
  refine ⟨setValuedIsChainTransitive_invSetValued hFcl hF hsurj, fun hinv ↦ ?_⟩
  have hback := setValuedIsChainTransitive_invSetValued hInvCl hInvUHC hInvSurj hinv
  rwa [invSetValued_invSetValued] at hback

end ChainTransitivityDuality

/-! ### Proposition 4.3(5): Unconditional chain mixing duality -/

section ChainMixingDuality

private lemma setValuedIsChainTransitive_of_setValuedIsChainMixing {X : Type*}
    [PseudoMetricSpace X] {F : X → Set X} (hmix : SetValuedIsChainMixing F) :
    SetValuedIsChainTransitive F := by
  intro x y δ hδ
  obtain ⟨N, hN⟩ := hmix x y δ hδ
  obtain ⟨z, hz0, hzn, hz⟩ := hN (max N 1) (le_max_left N 1) (le_max_right N 1)
  exact ⟨max N 1, le_max_right N 1, z, hz0, hzn, hz⟩

private lemma mod_eq_of_add_mod_eq_zero {p a b m : ℕ} (ha : a < p) (hb : b < p)
    (h1 : (a + m) % p = 0) (h2 : (b + m) % p = 0) : a = b := by
  have h1' : (a + m % p) % p = 0 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt ha] at h1
    rwa [Nat.add_mod, Nat.mod_eq_of_lt ha, Nat.mod_mod]
  have h2' : (b + m % p) % p = 0 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hb] at h2
    rwa [Nat.add_mod, Nat.mod_eq_of_lt hb, Nat.mod_mod]
  have hm : m % p < p := Nat.mod_lt m (by omega)
  by_cases hm0 : m % p = 0
  · rw [hm0, add_zero, Nat.mod_eq_of_lt ha] at h1'
    rw [hm0, add_zero, Nat.mod_eq_of_lt hb] at h2'
    exact h1'.trans h2'.symm
  · have hsum1 : 0 < a + m % p ∧ a + m % p < 2 * p := by omega
    have hsum2 : 0 < b + m % p ∧ b + m % p < 2 * p := by omega
    have heq1 : a + m % p = p := by
      by_cases hlt : a + m % p < p
      · rw [Nat.mod_eq_of_lt hlt] at h1'
        omega
      · have hsub : a + m % p - p < p := by omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at h1'
        omega
    have heq2 : b + m % p = p := by
      by_cases hlt : b + m % p < p
      · rw [Nat.mod_eq_of_lt hlt] at h2'
        omega
      · have hsub : b + m % p - p < p := by omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at h2'
        omega
    omega

private lemma succ_mod_inj {p a b : ℕ} (ha : a < p) (hb : b < p)
    (h : (a + 1) % p = (b + 1) % p) : a = b := by
  by_cases hpa : a + 1 < p <;> by_cases hpb : b + 1 < p
  · rw [Nat.mod_eq_of_lt hpa, Nat.mod_eq_of_lt hpb] at h
    omega
  · have hbe : b + 1 = p := by omega
    rw [Nat.mod_eq_of_lt hpa, hbe, Nat.mod_self] at h
    omega
  · have hae : a + 1 = p := by omega
    rw [hae, Nat.mod_self, Nat.mod_eq_of_lt hpb] at h
    omega
  · omega

private lemma revMod_succ {p i : ℕ} (hp : 2 ≤ p) :
    (((p - (i + 1) % p) % p) + 1) % p = (p - i % p) % p := by
  have hi : i % p < p := Nat.mod_lt i (by omega)
  have hadd : (i + 1) % p = (i % p + 1) % p := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < p by omega)]
  by_cases hi0 : i % p = 0
  · have hsucc : (i + 1) % p = 1 := by
      rw [hadd, hi0, zero_add, Nat.mod_eq_of_lt (show 1 < p by omega)]
    rw [hi0, Nat.sub_zero, Nat.mod_self, hsucc]
    have hlt : p - 1 < p := by omega
    rw [Nat.mod_eq_of_lt hlt, show p - 1 + 1 = p by omega, Nat.mod_self]
  · by_cases hip : i % p = p - 1
    · have hsucc : (i + 1) % p = 0 := by
        rw [hadd, hip, show p - 1 + 1 = p by omega, Nat.mod_self]
      rw [hip, hsucc, Nat.sub_zero, Nat.mod_self, zero_add,
        Nat.mod_eq_of_lt (show 1 < p by omega)]
      have h1 : p - (p - 1) = 1 := by omega
      rw [h1, Nat.mod_eq_of_lt (show 1 < p by omega)]
    · have hsucc : (i + 1) % p = i % p + 1 := by
        rw [hadd]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hsucc]
      have hlt1 : p - (i % p + 1) < p := by omega
      have hlt2 : p - i % p < p := by omega
      rw [Nat.mod_eq_of_lt hlt1, show p - (i % p + 1) + 1 = p - i % p by omega,
        Nat.mod_eq_of_lt hlt2]

/-- One-way transfer of chain mixing from `F` to `invSetValued F` without lower hemicontinuity
(`\label{prop1}`(5)). -/
private lemma setValuedIsChainMixing_invSetValued {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : X → Set X} (hFcl : IsNonemptyClosedValued F) (hF : UpperHemicontinuous F)
    (hsurj : ∀ x : X, ∃ y : X, x ∈ F y) (hF_cm : SetValuedIsChainMixing F) :
    SetValuedIsChainMixing (invSetValued F) := by
  by_contra hnot
  have hex : ∃ a b : X, ∃ δ > 0, ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧
      ¬ ∃ w : ℕ → X, w 0 = a ∧ w n = b ∧ IsSetValuedDeltaChain (invSetValued F) δ n w := by
    by_contra hall
    push Not at hall
    exact hnot fun a b δ hδ ↦ hall a b δ hδ
  obtain ⟨a, b, δ, hδ, hno⟩ := hex
  let G : X → Set X := invSetValued F
  have hG_ne : ∀ u : X, (G u).Nonempty := hsurj
  have hF_ct : SetValuedIsChainTransitive F :=
    setValuedIsChainTransitive_of_setValuedIsChainMixing hF_cm
  have hG_ct : SetValuedIsChainTransitive G :=
    setValuedIsChainTransitive_invSetValued hFcl hF hsurj hF_ct
  let x₀ : X := a
  let R : ℕ → Set X := fun n ↦
    {z : X | ∃ w : ℕ → X, w 0 = x₀ ∧ w n = z ∧ IsSetValuedDeltaChain G δ n w}
  have hR_open : ∀ n ≥ 1, IsOpen (R n) := fun n hn ↦ isOpen_deltaChainReachable hG_ne x₀ hn
  let S : Set ℕ := {m : ℕ | 1 ≤ m ∧ x₀ ∈ R m}
  have hS_pos : ∀ m ∈ S, 1 ≤ m := fun _ hm ↦ hm.1
  have hS_ne : S.Nonempty := by
    obtain ⟨m, hm, w, hw0, hwm, hwc⟩ := hG_ct x₀ x₀ δ hδ
    exact ⟨m, hm, w, hw0, hwm, hwc⟩
  have hS_add : ∀ {u v : ℕ}, u ∈ S → v ∈ S → u + v ∈ S := by
    rintro u v ⟨hu, wu, hwu0, hwuu, hwuc⟩ ⟨hv, wv, hwv0, hwvv, hwvc⟩
    obtain ⟨h0, hend, hch⟩ := hwuc.append hwvc (hwuu.trans hwv0.symm)
    rw [hwu0] at h0
    rw [hwvv] at hend
    exact ⟨by omega, fun i ↦ if i ≤ u then wu i else wv (i - u), h0, hend, hch⟩
  obtain ⟨p, hp1, K, hp_dvd, hp_ge⟩ := exists_period_of_add_closed hS_pos hS_add hS_ne
  have hp2 : 2 ≤ p := by
    by_contra hp_lt
    have hpeq : p = 1 := by omega
    subst hpeq
    obtain ⟨k₁, hk₁, w₁, hw₁0, hw₁k, hw₁c⟩ := hG_ct a x₀ δ hδ
    obtain ⟨k₂, hk₂, w₂, hw₂0, hw₂k, hw₂c⟩ := hG_ct x₀ b δ hδ
    let N : ℕ := k₁ + max K 1 + k₂
    obtain ⟨n, hnN, _, hn_no⟩ := hno N
    let t : ℕ := n - (k₁ + k₂)
    have htK : t ≥ K := by omega
    have ht1 : 1 ≤ t := by omega
    have htS : t ∈ S := by simpa only [mul_one] using hp_ge t htK ht1
    obtain ⟨_, wt, hwt0, hwtt, hwtc⟩ := htS
    obtain ⟨h0', hend', hch'⟩ := hw₁c.append hwtc (hw₁k.trans hwt0.symm)
    let w₁₂ : ℕ → X := fun i ↦ if i ≤ k₁ then w₁ i else wt (i - k₁)
    have hw12_0 : w₁₂ 0 = a := h0'.trans hw₁0
    have hw12_end : w₁₂ (k₁ + t) = x₀ := hend'.trans hwtt
    obtain ⟨h0'', hend'', hch''⟩ := hch'.append hw₂c (hw12_end.trans hw₂0.symm)
    have hsum : (k₁ + t) + k₂ = n := by omega
    have h0_final : (fun i ↦ if i ≤ k₁ + t then w₁₂ i else w₂ (i - (k₁ + t))) 0 = a :=
      h0''.trans hw12_0
    have hend_final : (fun i ↦ if i ≤ k₁ + t then w₁₂ i else w₂ (i - (k₁ + t))) n = b := by
      rw [← hsum]
      exact hend''.trans hw₂k
    rw [hsum] at hch''
    exact hn_no ⟨fun i ↦ if i ≤ k₁ + t then w₁₂ i else w₂ (i - (k₁ + t)),
      h0_final, hend_final, hch''⟩
  let U : Fin p → Set X := fun r ↦ {z : X | ∃ n ≥ 1, n % p = r.1 ∧ z ∈ R n}
  have hU_open : ∀ r : Fin p, IsOpen (U r) := by
    intro r
    have heq : U r = ⋃ n ∈ {n : ℕ | 1 ≤ n ∧ n % p = r.1}, R n := by
      ext z
      simp [U, and_assoc]
    rw [heq]
    exact isOpen_biUnion fun n hn ↦ hR_open n hn.1
  have hU_disj : ∀ {r₁ r₂ : Fin p}, r₁ ≠ r₂ → Disjoint (U r₁) (U r₂) := by
    intro r₁ r₂ hne
    rw [Set.disjoint_left]
    rintro z ⟨n₁, hn₁, hr₁, hz₁⟩ ⟨n₂, hn₂, hr₂, hz₂⟩
    obtain ⟨m, hm, wm, hwm0, hwmm, hwmc⟩ := hG_ct z x₀ δ hδ
    obtain ⟨w₁, hw₁0, hw₁n, hw₁c⟩ := hz₁
    obtain ⟨w₂, hw₂0, hw₂n, hw₂c⟩ := hz₂
    obtain ⟨ha0, haend, hac⟩ := hw₁c.append hwmc (hw₁n.trans hwm0.symm)
    rw [hw₁0] at ha0
    rw [hwmm] at haend
    have hm₁ : n₁ + m ∈ S :=
      ⟨by omega, fun i ↦ if i ≤ n₁ then w₁ i else wm (i - n₁), ha0, haend, hac⟩
    obtain ⟨hb0, hbend, hbc⟩ := hw₂c.append hwmc (hw₂n.trans hwm0.symm)
    rw [hw₂0] at hb0
    rw [hwmm] at hbend
    have hm₂ : n₂ + m ∈ S :=
      ⟨by omega, fun i ↦ if i ≤ n₂ then w₂ i else wm (i - n₂), hb0, hbend, hbc⟩
    have hdvd₁ : (n₁ + m) % p = 0 := Nat.mod_eq_zero_of_dvd (hp_dvd _ hm₁)
    have hdvd₂ : (n₂ + m) % p = 0 := Nat.mod_eq_zero_of_dvd (hp_dvd _ hm₂)
    have hmod₁ : (r₁.1 + m) % p = 0 := by
      rw [Nat.add_mod, ← hr₁, Nat.mod_mod, ← Nat.add_mod]
      exact hdvd₁
    have hmod₂ : (r₂.1 + m) % p = 0 := by
      rw [Nat.add_mod, ← hr₂, Nat.mod_mod, ← Nat.add_mod]
      exact hdvd₂
    exact hne (Fin.ext (mod_eq_of_add_mod_eq_zero r₁.isLt r₂.isLt hmod₁ hmod₂))
  have hU_cover : ∀ z : X, ∃ r : Fin p, z ∈ U r := by
    intro z
    obtain ⟨n, hn, w, hw0, hwn, hwc⟩ := hG_ct x₀ z δ hδ
    exact ⟨⟨n % p, Nat.mod_lt n (by omega)⟩, n, hn, rfl, w, hw0, hwn, hwc⟩
  have hU_closed : ∀ r : Fin p, IsClosed (U r) := by
    intro r
    rw [← isOpen_compl_iff]
    have heq : (U r)ᶜ = ⋃ s ∈ {s : Fin p | s ≠ r}, U s := by
      ext z
      simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
      constructor
      · intro hz
        obtain ⟨s, hzs⟩ := hU_cover z
        exact ⟨s, fun hsr ↦ hz (hsr ▸ hzs), hzs⟩
      · rintro ⟨s, hsr, hzs⟩ hzr
        exact Set.disjoint_left.mp (hU_disj hsr) hzs hzr
    rw [heq]
    exact isOpen_biUnion fun s _ ↦ hU_open s
  have hU_step : ∀ r : Fin p, ∀ u ∈ U r,
      G u ⊆ U ⟨(r.1 + 1) % p, Nat.mod_lt _ (by omega)⟩ := by
    rintro r u ⟨n, hn, hrn, w, hw0, hwn, hwc⟩ v hv
    let w' : ℕ → X := fun j ↦ if j ≤ n then w j else v
    refine ⟨n + 1, by omega, ?_, w', by simp [w', hw0], by simp [w'], fun j hj ↦ ?_⟩
    · rw [Nat.add_mod, hrn, Nat.mod_eq_of_lt (show 1 < p by omega)]
    · by_cases hjn : j < n
      · have hwj : w' j = w j := ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hjn.le)
        have hwj1 : w' (j + 1) = w (j + 1) :=
          ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (Nat.succ_le_of_lt hjn))
        rw [hwj, hwj1]
        exact hwc j hjn
      · have hjeq : j = n := by omega
        subst hjeq
        have hwj : w' j = u := by simpa [w'] using hwn
        have hwj1 : w' (j + 1) = v :=
          ite_eq_right_iff.mpr fun hle ↦ False.elim (Nat.not_succ_le_self j hle)
        rw [hwj, hwj1, Metric.infDist_zero_of_mem hv]
        exact hδ
  have hx₀_U0 : x₀ ∈ U ⟨0, by omega⟩ := by
    obtain ⟨m₀, hm₀, w, hw0, hwm, hwc⟩ := hS_ne
    exact ⟨m₀, hm₀, Nat.mod_eq_zero_of_dvd (hp_dvd m₀ ⟨hm₀, w, hw0, hwm, hwc⟩), w, hw0, hwm, hwc⟩
  have hU_ne : ∀ r : Fin p, (U r).Nonempty := by
    have hnat : ∀ k : ℕ, ∀ hk : k < p, (U ⟨k, hk⟩).Nonempty := by
      intro k
      induction k with
      | zero => intro _; exact ⟨x₀, hx₀_U0⟩
      | succ k ih =>
        intro hk
        obtain ⟨u, hu⟩ := ih (by omega)
        obtain ⟨v, hv⟩ := hG_ne u
        have hvU := hU_step ⟨k, by omega⟩ u hu hv
        have heq : (⟨(k + 1) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) = ⟨k + 1, hk⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hk)
        rw [heq] at hvU
        exact ⟨v, hvU⟩
    intro r
    exact hnat r.1 r.isLt
  have hF_step : ∀ r : Fin p,
      ∀ q ∈ U ⟨(r.1 + 1) % p, Nat.mod_lt _ (by omega)⟩, F q ⊆ U r := by
    intro r q hq y hyF
    obtain ⟨s, hys⟩ := hU_cover y
    have hq_s := hU_step s y hys (mem_invSetValued_iff.mpr hyF)
    by_cases hsr : s = r
    · exact hsr ▸ hys
    · exfalso
      have hs_ne : (⟨(s.1 + 1) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) ≠
          ⟨(r.1 + 1) % p, Nat.mod_lt _ (by omega)⟩ := by
        intro heq
        apply hsr
        exact Fin.ext (succ_mod_inj s.isLt r.isLt (congrArg Fin.val heq))
      exact Set.disjoint_left.mp (hU_disj hs_ne) hq_s hq
  have hclear_r : ∀ r : Fin p, ∃ η_r > 0, ∀ u ∈ U r, ∀ w : X, dist w u < η_r → w ∈ U r := by
    intro r
    have hcomp : IsCompact (U r) := (hU_closed r).isCompact
    have hc_ne : (U r)ᶜ.Nonempty := by
      let r' : Fin p := ⟨(r.1 + 1) % p, Nat.mod_lt _ (by omega)⟩
      obtain ⟨u', hu'⟩ := hU_ne r'
      have hne : r' ≠ r := by
        intro heq
        have hval : (r.1 + 1) % p = r.1 := congrArg Fin.val heq
        by_cases hlt : r.1 + 1 < p
        · rw [Nat.mod_eq_of_lt hlt] at hval
          omega
        · have he : r.1 + 1 = p := by omega
          rw [he, Nat.mod_self] at hval
          omega
      exact ⟨u', fun hmem ↦ Set.disjoint_left.mp (hU_disj hne) hu' hmem⟩
    obtain ⟨u_min, hu_min_mem, hu_min⟩ :=
      hcomp.exists_isMinOn (hU_ne r) (Metric.continuous_infDist_pt (U r)ᶜ).continuousOn
    let η_r : ℝ := Metric.infDist u_min (U r)ᶜ
    have hη_r : 0 < η_r :=
      ((hU_open r).isClosed_compl.notMem_iff_infDist_pos hc_ne).mp (fun hc ↦ hc hu_min_mem)
    refine ⟨η_r, hη_r, fun u hu w hw ↦ ?_⟩
    by_contra hw_not
    have hle : η_r ≤ Metric.infDist u (U r)ᶜ := hu_min hu
    have hle2 : Metric.infDist u (U r)ᶜ ≤ dist u w := Metric.infDist_le_dist_of_mem hw_not
    rw [dist_comm] at hw
    linarith
  choose η_fn hη_pos hη_prop using hclear_r
  have hfin_ne : (Finset.univ : Finset (Fin p)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let η : ℝ := Finset.univ.inf' hfin_ne η_fn
  have hη : 0 < η := (Finset.lt_inf'_iff hfin_ne).mpr fun r _ ↦ hη_pos r
  obtain ⟨N, hN⟩ := hF_cm x₀ x₀ η hη
  let n : ℕ := p * N + 1
  have hnN : N ≤ n := by
    have : 2 * N ≤ p * N := Nat.mul_le_mul_right N hp2
    omega
  obtain ⟨w, hw0, hwn, hw_chain⟩ := hN n hnN (by omega)
  let revMod : ℕ → Fin p := fun i ↦ ⟨(p - i % p) % p, Nat.mod_lt _ (by omega)⟩
  have hw_class : ∀ i ≤ n, w i ∈ U (revMod i) := by
    intro i hi
    induction i with
    | zero =>
      have hz : revMod 0 = ⟨0, by omega⟩ := by
        apply Fin.ext
        simp [revMod]
      rw [hz, hw0]
      exact hx₀_U0
    | succ i ih =>
      have hi_mem : w i ∈ U (revMod i) := ih (Nat.le_of_succ_le hi)
      have hsucc_eq : ⟨((revMod (i + 1)).1 + 1) % p, Nat.mod_lt _ (by omega)⟩ = revMod i := by
        apply Fin.ext
        exact revMod_succ hp2
      have hi_mem' : w i ∈ U ⟨((revMod (i + 1)).1 + 1) % p, Nat.mod_lt _ (by omega)⟩ := by
        rwa [hsucc_eq]
      obtain ⟨y, hyF, hydist⟩ := (Metric.infDist_lt_iff (hFcl (w i)).1).mp (hw_chain i (by omega))
      have hyU : y ∈ U (revMod (i + 1)) := hF_step (revMod (i + 1)) (w i) hi_mem' hyF
      have hη_le : η ≤ η_fn (revMod (i + 1)) := Finset.inf'_le η_fn (Finset.mem_univ _)
      exact hη_prop (revMod (i + 1)) y hyU (w (i + 1)) (lt_of_lt_of_le hydist hη_le)
  have hxn : x₀ ∈ U (revMod n) := hwn ▸ hw_class n le_rfl
  have hn_mod : n % p = 1 := by
    simp only [n]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (show 1 < p by omega)]
  have hrev_ne : revMod n ≠ ⟨0, by omega⟩ := by
    intro heq
    have hval := congrArg Fin.val heq
    simp only [revMod, hn_mod, Nat.mod_eq_of_lt (show p - 1 < p by omega)] at hval
    omega
  exact Set.disjoint_left.mp (hU_disj hrev_ne) hxn hx₀_U0

/-- Proposition 4.3(5): for a surjective upper hemicontinuous set-valued map
`F : X → 2^X` on a compact metric space `X`, `F` is chain mixing if and only if `invSetValued F`
is chain mixing (holds unconditionally without lower hemicontinuity). -/
theorem setValuedIsChainMixing_iff_invSetValued {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : X → Set X} (hFcl : IsNonemptyClosedValued F) (hF : UpperHemicontinuous F)
    (hsurj : ∀ x : X, ∃ y : X, x ∈ F y) :
    SetValuedIsChainMixing F ↔ SetValuedIsChainMixing (invSetValued F) := by
  have hGraph : HasClosedGraph F := hasClosedGraph_of_upperHemicontinuous hF fun x ↦ (hFcl x).2
  have hInvCl : IsNonemptyClosedValued (invSetValued F) :=
    isNonemptyClosedValued_invSetValued hGraph hsurj
  have hInvUHC : UpperHemicontinuous (invSetValued F) := upperHemicontinuous_invSetValued hGraph
  have hInvSurj : ∀ x : X, ∃ y : X, x ∈ invSetValued F y := fun x ↦ (hFcl x).1
  refine ⟨setValuedIsChainMixing_invSetValued hFcl hF hsurj, fun hinv ↦ ?_⟩
  have hback := setValuedIsChainMixing_invSetValued hInvCl hInvUHC hInvSurj hinv
  rwa [invSetValued_invSetValued] at hback

end ChainMixingDuality

end Papers.arxiv_2607_17325
