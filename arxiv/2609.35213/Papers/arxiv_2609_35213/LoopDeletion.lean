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

public import Papers.arxiv_2609_35213.IntermediateReturns

/-!
# Local Non-Return Indicators, Range Approximation, and Loop Deletion

This module formalizes Section 6 (`R-bridges.tex`, lines 747--838)
of Itai Benjamini, *Very sharp distance and range transitions for random walk bridges on Ramanujan
graphs* (`arXiv:2609.35213`), proved under standard Lean axioms.

## Main declarations

- **Local non-return indicators and approximating sum**:
  `localNoReturnInd`, `localNoReturnInd_def`, `localNoReturnInd_nonneg`,
  `localNoReturnInd_le_one`, `approxRange`, `approxRange_def`, `approxRange_nonneg`,
  `approxRange_le_one`.
- **Range approximation (`\label{lem:rangeapprox}`, `\label{eq:rangeapprox}`)**:
  `abs_sum_localNoReturnInd_sub_bridgeVisitedCard_le`,
  `bridgeExpect_abs_approxRange_sub_bridgeNormalizedRange_le`, `lemma_rangeapprox`.
- **Loop-deletion identity (`\label{lem:looperasure}`, `\label{eq:looperasure}`)**:
  `cyclicWindow`, `cyclicWindow_def`, `mem_cyclicWindow_iff`, `card_cyclicWindow_le`,
  `lemma_looperasure`.

## Source correspondence

Corresponds to Section 6 (`The range law`, lines 747--838: `Q_i`, `Y_{m,L}`,
`\label{lem:rangeapprox}`, `\label{eq:rangeapprox}`, `\label{lem:looperasure}`, and
`\label{eq:looperasure}`) of `R-bridges.tex` (`arXiv:2609.35213`).

-/

public section

open Filter Finset SimpleGraph
open scoped Topology

namespace Papers.arxiv_2609_35213

/-! ### 1. Local Non-Return Indicators and Approximating Range -/

section LocalIndicators

/-- Local non-return indicator $Q_i = \mathbf{1}_{\{X_{i \bmod m} \notin
\{X_{(i+1)\bmod m}, \ldots, X_{(i+L)\bmod m}\}\}}$. -/
noncomputable def localNoReturnInd {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (L : ℕ) (w : WalkOfLength G o o m) (i : ℕ) : ℝ := by
  classical
  exact if ∀ r ∈ Finset.Icc 1 L, w.val.getVert (i % m) ≠ w.val.getVert ((i + r) % m)
    then 1 else 0

/-- Definitional expansion of `localNoReturnInd`. -/
theorem localNoReturnInd_def {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (L : ℕ) (w : WalkOfLength G o o m) (i : ℕ) :
    localNoReturnInd L w i = by
      classical
      exact if ∀ r ∈ Finset.Icc 1 L, w.val.getVert (i % m) ≠ w.val.getVert ((i + r) % m)
        then 1 else 0 := by
  unfold localNoReturnInd; rfl

/-- Characterization of `localNoReturnInd L w i = 1`. -/
theorem localNoReturnInd_eq_one_iff {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (L : ℕ) (w : WalkOfLength G o o m) (i : ℕ) :
    localNoReturnInd L w i = 1 ↔
      ∀ r ∈ Finset.Icc 1 L, w.val.getVert (i % m) ≠ w.val.getVert ((i + r) % m) := by
  classical
  rw [localNoReturnInd_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by norm_num) h

/-- Nonnegativity $0 \le Q_i$. -/
theorem localNoReturnInd_nonneg {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (L : ℕ) (w : WalkOfLength G o o m) (i : ℕ) : 0 ≤ localNoReturnInd L w i := by
  classical rw [localNoReturnInd_def]; split_ifs <;> norm_num

/-- Upper bound $Q_i \le 1$. -/
theorem localNoReturnInd_le_one {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (L : ℕ) (w : WalkOfLength G o o m) (i : ℕ) : localNoReturnInd L w i ≤ 1 := by
  classical rw [localNoReturnInd_def]; split_ifs <;> norm_num

/-- Approximating normalized range $Y_{m,L} = \frac{1}{m} \sum_{i = 0}^{m - 1} Q_i$. -/
noncomputable def approxRange {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (L : ℕ) (w : WalkOfLength G o o m) : ℝ :=
  (∑ i ∈ Finset.range m, localNoReturnInd L w i) / (m : ℝ)

/-- Definitional expansion of `approxRange`. -/
theorem approxRange_def {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (L : ℕ) (w : WalkOfLength G o o m) :
    approxRange L w = (∑ i ∈ Finset.range m, localNoReturnInd L w i) / (m : ℝ) := by
  unfold approxRange; rfl

/-- Nonnegativity $0 \le Y_{m,L}$. -/
theorem approxRange_nonneg {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (L : ℕ) (w : WalkOfLength G o o m) : 0 ≤ approxRange L w := by
  rw [approxRange_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ localNoReturnInd_nonneg L w i) (Nat.cast_nonneg m)

/-- Unit upper bound $Y_{m,L} \le 1$. -/
theorem approxRange_le_one {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (L : ℕ) (w : WalkOfLength G o o m) : approxRange L w ≤ 1 := by
  rw [approxRange_def]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))]
    calc
      ∑ i ∈ Finset.range m, localNoReturnInd L w i ≤ ∑ _i ∈ Finset.range m, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ localNoReturnInd_le_one L w i
      _ = m := by simp

end LocalIndicators

/-! ### 2. Deterministic Cyclic-Gap Inequality and Lemma `lem:rangeapprox` -/

section RangeApproximation

private noncomputable def visitTimes {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (w : WalkOfLength G o o m) (v : V) : Finset ℕ := by
  classical exact (Finset.range m).filter fun i ↦ w.val.getVert i = v

private lemma mem_visitTimes {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (w : WalkOfLength G o o m) (v : V) (i : ℕ) :
    i ∈ visitTimes w v ↔ i < m ∧ w.val.getVert i = v := by classical simp [visitTimes]

private def cyclicGap {m : ℕ} (I : Finset ℕ) (k : Fin I.card) : ℕ :=
  let t := I.orderEmbOfFin rfl
  if h : k.1 + 1 < I.card then t ⟨k.1 + 1, h⟩ - t k
  else m + t ⟨0, Nat.zero_lt_of_lt k.2⟩ - t k

private lemma cyclicGap_pos {m : ℕ} (I : Finset ℕ) (hI : ∀ i ∈ I, i < m) (k : Fin I.card) :
    1 ≤ cyclicGap (m := m) I k := by
  dsimp only [cyclicGap]; set t := I.orderEmbOfFin rfl
  split_ifs with h
  · have hlt : t k < t ⟨k.1 + 1, h⟩ := t.strictMono (by simp [Fin.lt_def]); omega
  · have hk_lt : t k < m := hI _ (Finset.orderEmbOfFin_mem I rfl k)
    have h0_le : t ⟨0, Nat.zero_lt_of_lt k.2⟩ ≤ t k :=
      t.monotone (by simp only [Fin.le_def]; exact Nat.zero_le _)
    omega

private lemma sum_cyclicGap {m : ℕ} (I : Finset ℕ) (hs : I.Nonempty) (hI : ∀ i ∈ I, i < m) :
    ∑ k : Fin I.card, cyclicGap (m := m) I k = m := by
  have hs_pos : 0 < I.card := Finset.card_pos.mpr hs
  let t : Fin I.card ↪o ℕ := I.orderEmbOfFin rfl
  let g : ℕ → ℤ := fun j ↦
    if hj : j < I.card then (t ⟨j, hj⟩ : ℤ) else (t ⟨0, hs_pos⟩ : ℤ) + m
  have hterm : ∀ k : Fin I.card, (cyclicGap (m := m) I k : ℤ) = g (k.1 + 1) - g k.1 := fun k ↦ by
    have hgk : g k.1 = (t k : ℤ) := by simp only [g, k.2, ↓reduceDIte]
    rw [hgk]; dsimp only [cyclicGap]
    change ((if h : k.1 + 1 < I.card then t ⟨k.1 + 1, h⟩ - t k
      else m + t ⟨0, Nat.zero_lt_of_lt k.2⟩ - t k : ℕ) : ℤ) = g (k.1 + 1) - t k
    split_ifs with h1
    · have hg1 : g (k.1 + 1) = (t ⟨k.1 + 1, h1⟩ : ℤ) := by dsimp only [g]; split_ifs; rfl
      have hle : t k ≤ t ⟨k.1 + 1, h1⟩ := t.monotone (by simp [Fin.le_def])
      rw [hg1]; omega
    · have hg1 : g (k.1 + 1) = (t ⟨0, hs_pos⟩ : ℤ) + m := by dsimp only [g]; split_ifs; rfl
      have h0_eq : (⟨0, Nat.zero_lt_of_lt k.2⟩ : Fin I.card) = ⟨0, hs_pos⟩ := Fin.ext rfl
      have h0_le : t ⟨0, hs_pos⟩ ≤ t k :=
        t.monotone (by simp only [Fin.le_def]; exact Nat.zero_le _)
      have hk_m : t k < m := hI _ (Finset.orderEmbOfFin_mem I rfl k)
      rw [hg1, h0_eq]; omega
  have htot : ∑ k : Fin I.card, (cyclicGap (m := m) I k : ℤ) = (m : ℤ) := by
    calc
      _ = ∑ k : Fin I.card, (g (k.1 + 1) - g k.1) := Finset.sum_congr rfl fun k _ ↦ hterm k
      _ = ∑ j ∈ Finset.range I.card, (g (j + 1) - g j) :=
            Fin.sum_univ_eq_sum_range (fun j ↦ g (j + 1) - g j) I.card
      _ = g I.card - g 0 := Finset.sum_range_sub g I.card
      _ = ((t ⟨0, hs_pos⟩ : ℤ) + m) - (t ⟨0, hs_pos⟩ : ℤ) := by
            have hg0 : g 0 = (t ⟨0, hs_pos⟩ : ℤ) := by dsimp only [g]; split_ifs; rfl
            have hgs : g I.card = (t ⟨0, hs_pos⟩ : ℤ) + m := by
              dsimp only [g]; split_ifs with h
              · exact False.elim (lt_irrefl I.card h)
              · rfl
            rw [hg0, hgs]
      _ = m := by ring
  exact_mod_cast htot

private lemma next_visit_eq_cyclicGap {m : ℕ} (I : Finset ℕ) (hI : ∀ i ∈ I, i < m)
    (k : Fin I.card) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m)
    (hmem : (I.orderEmbOfFin rfl k + r) % m ∈ I) :
    cyclicGap (m := m) I k ≤ r := by
  let t : Fin I.card ↪o ℕ := I.orderEmbOfFin rfl
  obtain ⟨k', hk'⟩ := show (t k + r) % m ∈ Set.range t by rwa [Finset.range_orderEmbOfFin]
  have htk_lt : t k < m := hI _ (Finset.orderEmbOfFin_mem I rfl k)
  have htk'_lt : t k' < m := hI _ (Finset.orderEmbOfFin_mem I rfl k')
  dsimp only [cyclicGap]
  change (if h : k.1 + 1 < I.card then t ⟨k.1 + 1, h⟩ - t k
    else m + t ⟨0, Nat.zero_lt_of_lt k.2⟩ - t k) ≤ r
  split_ifs with h1
  · have hlt_m : t ⟨k.1 + 1, h1⟩ < m := hI _ (Finset.orderEmbOfFin_mem I rfl ⟨k.1 + 1, h1⟩)
    have hkle : t k ≤ t ⟨k.1 + 1, h1⟩ := t.monotone (by simp [Fin.le_def])
    by_cases hlt : t k + r < m
    · rw [Nat.mod_eq_of_lt hlt] at hk'
      have hk_lt_k' : k < k' := by rw [← t.lt_iff_lt, hk']; omega
      have htle : t ⟨k.1 + 1, h1⟩ ≤ t k' := t.monotone (by
        simp only [Fin.le_def]; rw [Fin.lt_def] at hk_lt_k'; omega)
      omega
    · have : (t k + r) % m = t k + r - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · by_cases hlt : t k + r < m
    · rw [Nat.mod_eq_of_lt hlt] at hk'
      have hk_lt_k' : k < k' := by rw [← t.lt_iff_lt, hk']; omega
      have : k'.1 < I.card := k'.2; rw [Fin.lt_def] at hk_lt_k'; omega
    · have hmod : (t k + r) % m = t k + r - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h0le : t ⟨0, Nat.zero_lt_of_lt k.2⟩ ≤ t k' :=
        t.monotone (by simp only [Fin.le_def]; exact Nat.zero_le _)
      omega

private lemma cyclicGap_mem_I {m : ℕ} (I : Finset ℕ) (hI : ∀ i ∈ I, i < m)
    (k : Fin I.card) (hg : cyclicGap (m := m) I k < m) :
    (I.orderEmbOfFin rfl k + cyclicGap (m := m) I k) % m ∈ I := by
  let t : Fin I.card ↪o ℕ := I.orderEmbOfFin rfl
  change (t k + cyclicGap (m := m) I k) % m ∈ I
  dsimp only [cyclicGap] at hg ⊢
  change ((if h : k.1 + 1 < I.card then t ⟨k.1 + 1, h⟩ - t k
    else m + t ⟨0, Nat.zero_lt_of_lt k.2⟩ - t k) < m) at hg
  split_ifs with h1
  · have hlt := t.strictMono (by simp [Fin.lt_def] : k < ⟨k.1 + 1, h1⟩)
    have hlt_m : t ⟨k.1 + 1, h1⟩ < m := hI _ (Finset.orderEmbOfFin_mem I rfl ⟨k.1 + 1, h1⟩)
    rw [Nat.add_sub_cancel' hlt.le, Nat.mod_eq_of_lt hlt_m]
    exact Finset.orderEmbOfFin_mem I rfl ⟨k.1 + 1, h1⟩
  · have h0_lt : t ⟨0, Nat.zero_lt_of_lt k.2⟩ < m :=
      hI _ (Finset.orderEmbOfFin_mem I rfl ⟨0, Nat.zero_lt_of_lt k.2⟩)
    have h0_le : t ⟨0, Nat.zero_lt_of_lt k.2⟩ ≤ t k :=
      t.monotone (by simp only [Fin.le_def]; exact Nat.zero_le _)
    have hk_lt : t k < m := hI _ (Finset.orderEmbOfFin_mem I rfl k)
    rw [show t k + (m + t ⟨0, Nat.zero_lt_of_lt k.2⟩ - t k) = m + t ⟨0, Nat.zero_lt_of_lt k.2⟩
      by omega, Nat.add_mod_left, Nat.mod_eq_of_lt h0_lt]
    exact Finset.orderEmbOfFin_mem I rfl ⟨0, Nat.zero_lt_of_lt k.2⟩

private lemma localNoReturnInd_orderEmb_eq_one_iff {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (w : WalkOfLength G o o m) (v : V) (L : ℕ) (hLm : L < m) (k : Fin (visitTimes w v).card) :
    localNoReturnInd L w ((visitTimes w v).orderEmbOfFin rfl k) = 1 ↔
      L < cyclicGap (m := m) (visitTimes w v) k := by
  let I := visitTimes w v; let t : Fin I.card ↪o ℕ := I.orderEmbOfFin rfl
  have hI : ∀ i ∈ I, i < m := fun i hi ↦ ((mem_visitTimes w v i).mp hi).1
  have htk_mem : t k ∈ I := Finset.orderEmbOfFin_mem I rfl k
  have htk_lt : t k < m := hI _ htk_mem
  have htk_val : w.val.getVert (t k) = v := ((mem_visitTimes w v _).mp htk_mem).2
  change localNoReturnInd L w (t k) = 1 ↔ L < cyclicGap (m := m) I k
  rw [localNoReturnInd_eq_one_iff]
  refine ⟨fun hno ↦ ?_, fun hlt r hr heq ↦ ?_⟩
  · by_contra! hle
    have hg_mem : cyclicGap (m := m) I k ∈ Finset.Icc 1 L :=
      Finset.mem_Icc.mpr ⟨cyclicGap_pos I hI k, hle⟩
    have hmem' := cyclicGap_mem_I I hI k (hle.trans_lt hLm)
    exact hno (cyclicGap (m := m) I k) hg_mem
      (by rw [Nat.mod_eq_of_lt htk_lt, htk_val, ((mem_visitTimes w v _).mp hmem').2])
  · rw [Finset.mem_Icc] at hr; rw [Nat.mod_eq_of_lt htk_lt, htk_val] at heq
    have hmem' : (t k + r) % m ∈ I :=
      (mem_visitTimes w v _).mpr ⟨Nat.mod_lt _ (by omega), heq.symm⟩
    have hle := next_visit_eq_cyclicGap I hI k hr.1 (hr.2.trans_lt hLm) hmem'
    omega

/-- Deterministic cyclic-gap inequality (Section 6 of `R-bridges.tex`): for any bridge
`w : WalkOfLength G o o m` and `1 ≤ L < m / 2`,
`|(∑ i < m, Q_i) - V_m| ≤ L + ∑_{i < m} ∑_{r = L + 1}^{m - L - 1} 1_{X_i = X_{i + r}}`. -/
theorem abs_sum_localNoReturnInd_sub_bridgeVisitedCard_le {V : Type*} {G : SimpleGraph V} {o : V}
    {m L : ℕ} (w : WalkOfLength G o o m) (_hL1 : 1 ≤ L) (hLm : 2 * L < m) :
    |(∑ i ∈ Finset.range m, localNoReturnInd L w i) - (bridgeVisitedCard w : ℝ)| ≤
      (L : ℝ) + ∑ i ∈ Finset.range m, ∑ r ∈ Finset.Icc (L + 1) (m - L - 1),
        by
          classical
          exact if w.val.getVert (i % m) = w.val.getVert ((i + r) % m) then (1 : ℝ) else 0 := by
  classical
  have hm_pos : 0 < m := by omega
  have hLm' : L < m := by omega
  let vis := walkVisitedFinset w; let I : V → Finset ℕ := fun v ↦ visitTimes w v
  have hpart : ∀ v ∈ vis, (I v).Nonempty := fun v hv ↦ by
    obtain ⟨j, hjm, hjv⟩ := (mem_walkVisitedFinset_iff w v).mp hv
    exact ⟨j, (mem_visitTimes w v j).mpr ⟨hjm, hjv⟩⟩
  have hdisj : (vis : Set V).PairwiseDisjoint I := fun v₁ _ v₂ _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro j hj₁ hj₂
    exact hne (((mem_visitTimes w v₁ j).mp hj₁).2.symm.trans ((mem_visitTimes w v₂ j).mp hj₂).2)
  have hbiUnion : vis.biUnion I = Finset.range m := by
    ext j; simp only [Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun ⟨v, _, hvj⟩ ↦ ((mem_visitTimes w v j).mp hvj).1, fun hj ↦
      ⟨w.val.getVert j, (mem_walkVisitedFinset_iff w _).mpr ⟨j, hj, rfl⟩,
        (mem_visitTimes w _ j).mpr ⟨hj, rfl⟩⟩⟩
  let A : V → ℕ := fun v ↦
    ((Finset.univ : Finset (Fin (I v).card)).filter fun k ↦
      L < cyclicGap (m := m) (I v) k).card
  have hQ_v : ∀ v ∈ vis, ∑ i ∈ I v, localNoReturnInd L w i = (A v : ℝ) := fun v _ ↦ by
    let e := (I v).orderEmbOfFin rfl
    have hbij : ∑ i ∈ I v, localNoReturnInd L w i =
        ∑ k : Fin (I v).card, localNoReturnInd L w (e k) :=
      (Finset.sum_bij (fun k _ ↦ e k) (fun k _ ↦ Finset.orderEmbOfFin_mem (I v) rfl k)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun i hi ↦ by
          have hr : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
          obtain ⟨k, hk⟩ := hr; exact ⟨k, Finset.mem_univ _, hk⟩) (fun _ _ ↦ rfl)).symm
    rw [hbij]
    have h01 : ∀ k : Fin (I v).card,
        localNoReturnInd L w (e k) =
          if L < cyclicGap (m := m) (I v) k then (1 : ℝ) else 0 := fun k ↦ by
      by_cases hgt : L < cyclicGap (m := m) (I v) k
      · rw [(localNoReturnInd_orderEmb_eq_one_iff w v L hLm' k).mpr hgt,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hgt))]
      · have hne : localNoReturnInd L w (e k) ≠ 1 := by
          change ¬ (localNoReturnInd L w ((visitTimes w v).orderEmbOfFin rfl k) = 1)
          rwa [localNoReturnInd_orderEmb_eq_one_iff w v L hLm' k]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hgt h)), localNoReturnInd_def]
        rw [localNoReturnInd_def] at hne; split_ifs at hne ⊢
        · exact False.elim (hne rfl)
        · rfl
    simp_rw [h01, Finset.sum_boole]; simp [A]
  have hdiff_eq : (∑ i ∈ Finset.range m, localNoReturnInd L w i) - (bridgeVisitedCard w : ℝ) =
      ∑ v ∈ vis, ((A v : ℝ) - 1) := by
    have hsum_Q : ∑ i ∈ Finset.range m, localNoReturnInd L w i = ∑ v ∈ vis, (A v : ℝ) := by
      rw [← hbiUnion, Finset.sum_biUnion hdisj]; exact Finset.sum_congr rfl hQ_v
    have hV_eq : (bridgeVisitedCard w : ℝ) = ∑ _v ∈ vis, (1 : ℝ) := by
      rw [bridgeVisitedCard_def]; simp [vis]
    rw [hsum_Q, hV_eq, Finset.sum_sub_distrib]
  let pairsFor : V → ℕ := fun v ↦
    ∑ i ∈ I v, ∑ r ∈ Finset.Icc (L + 1) (m - L - 1),
      if w.val.getVert (i % m) = w.val.getVert ((i + r) % m) then 1 else 0
  have hsum_pairs : (∑ v ∈ vis, (pairsFor v : ℝ)) =
      ∑ i ∈ Finset.range m, ∑ r ∈ Finset.Icc (L + 1) (m - L - 1),
        by
          classical
          exact if w.val.getVert (i % m) = w.val.getVert ((i + r) % m) then (1 : ℝ) else 0 := by
    have hnat : ∑ v ∈ vis, pairsFor v =
        ∑ i ∈ Finset.range m, ∑ r ∈ Finset.Icc (L + 1) (m - L - 1),
          if w.val.getVert (i % m) = w.val.getVert ((i + r) % m) then 1 else 0 := by
      rw [← hbiUnion, Finset.sum_biUnion hdisj]
    calc
      ∑ v ∈ vis, (pairsFor v : ℝ) = ((∑ v ∈ vis, pairsFor v : ℕ) : ℝ) := by push_cast; rfl
      _ = _ := by
        rw [hnat]; push_cast
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases heq : w.val.getVert (i % m) = w.val.getVert ((i + r) % m) <;> simp [heq]
  have hterm : ∀ v ∈ vis, |(A v : ℝ) - 1| ≤
      (if A v = 0 then ((I v).card : ℝ) * (L : ℝ) / (m : ℝ) else (pairsFor v : ℝ)) := by
    intro v hv
    rcases eq_or_ne (A v) 0 with hA0 | hApos
    · rw [hA0, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
      have hcard_ge : (m : ℝ) ≤ ((I v).card : ℝ) * (L : ℝ) := by
        have hI : ∀ i ∈ I v, i < m := fun i hi ↦ ((mem_visitTimes w v i).mp hi).1
        have hle_L : ∀ k : Fin (I v).card, cyclicGap (m := m) (I v) k ≤ L := fun k ↦ by
          by_contra! hgt
          have hmem : k ∈ (Finset.univ : Finset (Fin (I v).card)).filter
              (fun j ↦ L < cyclicGap (m := m) (I v) j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩
          have : 0 < A v := Finset.card_pos.mpr ⟨k, hmem⟩
          omega
        exact_mod_cast (calc m = ∑ k : Fin (I v).card, cyclicGap (m := m) (I v) k :=
            (sum_cyclicGap (I v) (hpart v hv) hI).symm
          _ ≤ ∑ _k : Fin (I v).card, L := Finset.sum_le_sum fun k _ ↦ hle_L k
          _ = (I v).card * L := by simp)
      rw [Nat.cast_zero, show |(0 : ℝ) - 1| = 1 by norm_num, le_div_iff₀ (by exact_mod_cast hm_pos)]
      simpa using hcard_ge
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hApos h))]
      rcases eq_or_ne (A v) 1 with hA1 | hA2
      · rw [hA1]; norm_num
      · have hAge2 : 2 ≤ A v := by omega
        have hAv_le : A v ≤ pairsFor v := by
          have hI : ∀ i ∈ I v, i < m := fun i hi ↦ ((mem_visitTimes w v i).mp hi).1
          have hsum_g := sum_cyclicGap (I v) (hpart v hv) hI
          let largeSet := (Finset.univ : Finset (Fin (I v).card)).filter
            fun k ↦ L < cyclicGap (m := m) (I v) k
          have hlarge_le : ∀ k ∈ largeSet, cyclicGap (m := m) (I v) k ≤ m - L - 1 := fun k _ ↦ by
            obtain ⟨k', hk', hne⟩ := Finset.exists_mem_ne hAge2 k
            have hsum_two : cyclicGap (m := m) (I v) k + cyclicGap (m := m) (I v) k' ≤
                ∑ j : Fin (I v).card, cyclicGap (m := m) (I v) j := by
              have h := Finset.sum_le_sum_of_subset (Finset.subset_univ {k, k'})
                (f := fun j ↦ cyclicGap (m := m) (I v) j)
              rwa [Finset.sum_pair hne.symm] at h
            have hk'_gt : L < cyclicGap (m := m) (I v) k' := (Finset.mem_filter.mp hk').2
            omega
          let e := (I v).orderEmbOfFin rfl
          have hpair_ge : ∀ k ∈ largeSet, 1 ≤ ∑ r ∈ Finset.Icc (L + 1) (m - L - 1),
              if w.val.getVert ((e k) % m) = w.val.getVert ((e k + r) % m) then 1 else 0 :=
            fun k hk ↦ by
              have hg_gt : L < cyclicGap (m := m) (I v) k := (Finset.mem_filter.mp hk).2
              have hg_le : cyclicGap (m := m) (I v) k ≤ m - L - 1 := hlarge_le k hk
              have hg_mem : cyclicGap (m := m) (I v) k ∈ Finset.Icc (L + 1) (m - L - 1) :=
                Finset.mem_Icc.mpr ⟨by omega, hg_le⟩
              have hlt_m : cyclicGap (m := m) (I v) k < m := by omega
              have hnext_mem := cyclicGap_mem_I (I v) hI k hlt_m
              have hek_lt : e k < m := hI _ (Finset.orderEmbOfFin_mem (I v) rfl k)
              have heq_v : w.val.getVert ((e k) % m) =
                  w.val.getVert ((e k + cyclicGap (m := m) (I v) k) % m) := by
                rw [Nat.mod_eq_of_lt hek_lt,
                  ((mem_visitTimes w v _).mp (Finset.orderEmbOfFin_mem (I v) rfl k)).2,
                  ((mem_visitTimes w v _).mp hnext_mem).2]
              have hsingle := Finset.single_le_sum (s := Finset.Icc (L + 1) (m - L - 1))
                (f := fun r ↦
                  if w.val.getVert ((e k) % m) = w.val.getVert ((e k + r) % m) then 1 else 0)
                (fun _ _ ↦ Nat.zero_le _) hg_mem
              rwa [ite_eq_left_iff.mpr (fun h ↦ False.elim (h heq_v))] at hsingle
          calc
            A v = ∑ _k ∈ largeSet, 1 := by simp [largeSet, A]
            _ ≤ ∑ k ∈ largeSet, ∑ r ∈ Finset.Icc (L + 1) (m - L - 1),
                  if w.val.getVert ((e k) % m) = w.val.getVert ((e k + r) % m) then 1 else 0 :=
                Finset.sum_le_sum hpair_ge
            _ ≤ ∑ k : Fin (I v).card, ∑ r ∈ Finset.Icc (L + 1) (m - L - 1),
                  if w.val.getVert ((e k) % m) = w.val.getVert ((e k + r) % m) then 1 else 0 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
            _ = pairsFor v := Finset.sum_bij (fun k _ ↦ e k)
                  (fun k _ ↦ Finset.orderEmbOfFin_mem (I v) rfl k)
                  (fun _ _ _ _ h ↦ e.injective h)
                  (fun i hi ↦ by
                    have hr : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
                    obtain ⟨k, hk⟩ := hr; exact ⟨k, Finset.mem_univ _, hk⟩) (fun _ _ ↦ rfl)
        have hpos : (0 : ℝ) ≤ (A v : ℝ) - 1 := by
          have : (1 : ℝ) ≤ A v := by exact_mod_cast (by omega : 1 ≤ A v)
          linarith
        rw [abs_of_nonneg hpos]
        have : (A v : ℝ) ≤ (pairsFor v : ℝ) := by exact_mod_cast hAv_le
        linarith
  have hsum_zero_bound :
      (∑ v ∈ vis, if A v = 0 then ((I v).card : ℝ) * (L : ℝ) / (m : ℝ) else 0) ≤ (L : ℝ) := by
    have hcard_sum : (∑ v ∈ vis, ((I v).card : ℝ)) = (m : ℝ) := by
      have := Finset.card_biUnion hdisj (s := vis) (t := I)
      rw [hbiUnion, Finset.card_range] at this; exact_mod_cast this.symm
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    calc
      _ ≤ ∑ v ∈ vis, ((I v).card : ℝ) * (L : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum fun v _ ↦ by split_ifs <;> [exact le_rfl; positivity]
      _ = (∑ v ∈ vis, ((I v).card : ℝ)) * ((L : ℝ) / (m : ℝ)) := by
          simp_rw [mul_div_assoc, ← Finset.sum_mul]
      _ = (L : ℝ) := by rw [hcard_sum]; field_simp [hm0]
  rw [hdiff_eq, ← hsum_pairs]
  calc
    |∑ v ∈ vis, ((A v : ℝ) - 1)| ≤ ∑ v ∈ vis, |(A v : ℝ) - 1| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ vis,
          (if A v = 0 then ((I v).card : ℝ) * (L : ℝ) / (m : ℝ) else (pairsFor v : ℝ)) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ v ∈ vis,
          ((if A v = 0 then ((I v).card : ℝ) * (L : ℝ) / (m : ℝ) else 0) + (pairsFor v : ℝ)) :=
        Finset.sum_le_sum fun v _ ↦ by
          split_ifs <;> linarith [show (0 : ℝ) ≤ (pairsFor v : ℝ) by exact Nat.cast_nonneg _]
    _ = (∑ v ∈ vis, if A v = 0 then ((I v).card : ℝ) * (L : ℝ) / (m : ℝ) else 0) +
          ∑ v ∈ vis, (pairsFor v : ℝ) := Finset.sum_add_distrib
    _ ≤ (L : ℝ) + ∑ v ∈ vis, (pairsFor v : ℝ) := add_le_add_left hsum_zero_bound _

/-- General vertex-transitive bridge expectation bound for `|Y_{m,L} - W_m|` in terms of pair
return probabilities (used in both Section 6 and Section 8). -/
theorem bridgeExpect_abs_approxRange_sub_bridgeNormalizedRange_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D)
    (hD : 1 ≤ D) (hvt : G.IsVertexTransitive) (o : V) {m L : ℕ} (hm_even : Even m)
    (hL1 : 1 ≤ L) (hLm : 2 * L < m) :
    bridgeExpect G o m (fun w ↦ |approxRange L w - bridgeNormalizedRange w|) ≤
      (L : ℝ) / (m : ℝ) + ∑ r ∈ Finset.Icc (L + 1) (m - L - 1),
        returnProb G o r * returnProb G o (m - r) / returnProb G o m := by
  classical
  have hm_pos : 0 < m := by omega
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have : Nonempty (WalkOfLength G o o m) := nonempty_walkOfLength_self_even hreg hD o hm_even
  have hbc_pos : (0 : ℝ) < bridgeCount G o m := Nat.cast_pos.mpr (bridgeCount_pos G o m)
  have hpw : ∀ w : WalkOfLength G o o m,
      |approxRange L w - bridgeNormalizedRange w| ≤
        (L : ℝ) / (m : ℝ) +
          (∑ i ∈ Finset.range m, ∑ r ∈ Finset.Icc (L + 1) (m - L - 1),
            if w.val.getVert (i % m) = w.val.getVert ((i + r) % m) then (1 : ℝ) else 0) /
              (m : ℝ) := fun w ↦ by
    rw [approxRange_def, bridgeNormalizedRange_def, ← sub_div, abs_div, abs_of_pos hm_rpos,
      ← add_div]
    convert div_le_div_of_nonneg_right
      (abs_sum_localNoReturnInd_sub_bridgeVisitedCard_le w hL1 hLm) hm_rpos.le using 2
  have hcard_eq : (Fintype.card (WalkOfLength G o o m) : ℝ) = (bridgeCount G o m : ℝ) := by
    rw [bridgeCount_def, walkCount_def]
  have hpair_sum :
      (∑ i ∈ Finset.range m, ∑ r ∈ Finset.Icc (L + 1) (m - L - 1),
        bridgeProb G o m {w | w.val.getVert (i % m) = w.val.getVert ((i + r) % m)}) / (m : ℝ) =
      ∑ r ∈ Finset.Icc (L + 1) (m - L - 1),
        returnProb G o r * returnProb G o (m - r) / returnProb G o m := by
    have hsum_i :
        (∑ i ∈ Finset.range m, ∑ r ∈ Finset.Icc (L + 1) (m - L - 1),
          bridgeProb G o m {w | w.val.getVert (i % m) = w.val.getVert ((i + r) % m)}) =
        (m : ℝ) * ∑ r ∈ Finset.Icc (L + 1) (m - L - 1),
          returnProb G o r * returnProb G o (m - r) / returnProb G o m := by
      calc
        _ = ∑ _i ∈ Finset.range m, ∑ r ∈ Finset.Icc (L + 1) (m - L - 1),
              returnProb G o r * returnProb G o (m - r) / returnProb G o m :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r hr ↦ by
              rw [Finset.mem_Icc] at hr
              exact bridgeProb_getVert_mod_eq_pair hreg hD hvt o hm_even hm_pos i
                (by omega) (by omega)
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_i, mul_div_cancel_left₀ _ hm_rpos.ne']
  rw [bridgeExpect_def]
  calc
    (∑ w : WalkOfLength G o o m, |approxRange L w - bridgeNormalizedRange w|) /
        (bridgeCount G o m : ℝ)
        ≤ (∑ w : WalkOfLength G o o m,
            ((L : ℝ) / (m : ℝ) +
              (∑ i ∈ Finset.range m, ∑ r ∈ Finset.Icc (L + 1) (m - L - 1),
                if w.val.getVert (i % m) = w.val.getVert ((i + r) % m) then (1 : ℝ) else 0) /
                  (m : ℝ))) / (bridgeCount G o m : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ ↦ hpw w) hbc_pos.le
    _ = (L : ℝ) / (m : ℝ) +
          (∑ i ∈ Finset.range m, ∑ r ∈ Finset.Icc (L + 1) (m - L - 1),
            bridgeProb G o m {w | w.val.getVert (i % m) = w.val.getVert ((i + r) % m)}) /
              (m : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_eq,
            add_div, mul_div_cancel_left₀ _ hbc_pos.ne']
          congr 1; simp_rw [← Finset.sum_div]
          rw [div_div, mul_comm (m : ℝ) (bridgeCount G o m : ℝ), ← div_div, Finset.sum_comm]
          congr 1; rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [bridgeProb_def, Finset.sum_boole]; rfl
    _ = _ := by rw [hpair_sum]

/-- Lemma `lem:rangeapprox` (`\label{lem:rangeapprox}`, `\label{eq:rangeapprox}`): under the
hypotheses of `\label{thm:main}`, there exists $C > 0$ such that eventually along `l`, for all
admissible even $m \le B \log |V_i|$ and $1 \le L < m / 2$,
$\mathbb{E}^{\mathrm{br}}_{N,m}|Y_{m,L} - W_m| \le L / m + C (L^{-1/2} + m / |V_i|)$. -/
theorem lemma_rangeapprox {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D) {c B : ℝ}
    (hc : 0 < c) (hB : 0 < B) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i)
    (hR : ∀ i, IsRamanujan (G i) D) (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∀ m L : ℕ, Even m →
      (m : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ) → 1 ≤ L → 2 * L < m →
      bridgeExpect (G i) (o i) m (fun w ↦ |approxRange L w - bridgeNormalizedRange w|) ≤
        (L : ℝ) / (m : ℝ) +
          C * ((L : ℝ) ^ (-(1 / 2 : ℝ)) + (m : ℝ) / (Fintype.card (V i) : ℝ)) := by
  classical
  obtain ⟨C, hC_pos, hmid⟩ := lemma_middle hD hc hB o hR hvt hgirth hcard
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [hmid] with i hi m L hm_even hm_le hL1 hLm
  have h1 := bridgeExpect_abs_approxRange_sub_bridgeNormalizedRange_le
    (hR i).isRegularOfDegree (by omega) (hvt i) (o i) hm_even hL1 hLm
  have h2 := (hi m L hm_even hm_le hL1 hLm).2
  have hsub_le :
      (∑ r ∈ Finset.Icc (L + 1) (m - L - 1),
        returnProb (G i) (o i) r * returnProb (G i) (o i) (m - r) /
          returnProb (G i) (o i) m) ≤
        (∑ r ∈ Finset.Icc L (m - L),
          returnProb (G i) (o i) r * returnProb (G i) (o i) (m - r)) /
            returnProb (G i) (o i) m := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) (by omega))
      fun _ _ _ ↦ div_nonneg (mul_nonneg (returnProb_nonneg _ _ _) (returnProb_nonneg _ _ _))
        (returnProb_nonneg _ _ _)
  exact h1.trans (add_le_add_right (hsub_le.trans h2) ((L : ℝ) / (m : ℝ)))

end RangeApproximation

/-! ### 3. Exact Loop-Deletion Identity (`\label{lem:looperasure}`) -/

section LoopDeletion

/-- Cyclic window `{ (idx + t) % m | t ∈ range (L + 1) } ⊆ range m` of length `L + 1` starting at
`idx`. -/
def cyclicWindow (m L idx : ℕ) : Finset ℕ :=
  (Finset.range (L + 1)).image fun t ↦ (idx + t) % m

/-- Definitional expansion of `cyclicWindow`. -/
theorem cyclicWindow_def (m L idx : ℕ) :
    cyclicWindow m L idx = (Finset.range (L + 1)).image fun t ↦ (idx + t) % m := by
  unfold cyclicWindow; rfl

/-- Membership characterization for `cyclicWindow m L idx`. -/
@[simp, grind =]
theorem mem_cyclicWindow_iff {m L idx x : ℕ} :
    x ∈ cyclicWindow m L idx ↔ ∃ t ≤ L, (idx + t) % m = x := by
  simp only [cyclicWindow_def, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

/-- Cardinality bound `(cyclicWindow m L idx).card ≤ L + 1`. -/
theorem card_cyclicWindow_le (m L idx : ℕ) :
    (cyclicWindow m L idx).card ≤ L + 1 := by
  rw [cyclicWindow_def]
  exact (Finset.card_image_le).trans_eq (Finset.card_range (L + 1))

private def isFirstReturnInWindow {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (w : RootedClosedWalk G m) (idx r : ℕ) : Prop :=
  w.2.val.getVert (idx % m) = w.2.val.getVert ((idx + r) % m) ∧
    ∀ t ∈ Finset.Icc 1 (r - 1), w.2.val.getVert (idx % m) ≠ w.2.val.getVert ((idx + t) % m)

private lemma one_sub_localNoReturnInd_eq_sum {V : Type*} {G : SimpleGraph V} {o : V}
    {m L : ℕ} (w : WalkOfLength G o o m) (idx : ℕ) :
    1 - localNoReturnInd L w idx =
      ∑ r ∈ Finset.Icc 1 L, by
        classical
        exact if isFirstReturnInWindow (⟨o, w⟩ : RootedClosedWalk G m) idx r
          then (1 : ℝ) else 0 := by
  classical
  by_cases hall : ∀ r ∈ Finset.Icc 1 L, w.val.getVert (idx % m) ≠ w.val.getVert ((idx + r) % m)
  · rw [(localNoReturnInd_eq_one_iff L w idx).mpr hall, sub_self]
    exact (Finset.sum_eq_zero fun r hr ↦ by
      split_ifs with hfr <;> [exact False.elim (hall r hr hfr.1); rfl]).symm
  · have h0 : localNoReturnInd L w idx = 0 := by rw [localNoReturnInd_def]; split_ifs; rfl
    rw [h0, sub_zero]; push Not at hall
    let P : ℕ → Prop :=
      fun r ↦ 1 ≤ r ∧ r ≤ L ∧ w.val.getVert (idx % m) = w.val.getVert ((idx + r) % m)
    have hex : ∃ r, P r :=
      let ⟨r, hr, heq⟩ := hall; ⟨r, (Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2, heq⟩
    let r₀ := Nat.find hex
    have hr₀_spec : P r₀ := Nat.find_spec hex
    have hr₀_mem : r₀ ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨hr₀_spec.1, hr₀_spec.2.1⟩
    have hr₀_fr : isFirstReturnInWindow (⟨o, w⟩ : RootedClosedWalk G m) idx r₀ :=
      ⟨hr₀_spec.2.2, fun t ht heqt ↦ by
        rw [Finset.mem_Icc] at ht
        exact Nat.find_min hex (show t < r₀ by omega) ⟨ht.1, by omega, heqt⟩⟩
    have huniq : ∀ r ∈ Finset.Icc 1 L, r ≠ r₀ →
        ¬ isFirstReturnInWindow (⟨o, w⟩ : RootedClosedWalk G m) idx r := fun r hr hne hfr ↦ by
      rw [Finset.mem_Icc] at hr
      have hgt : r₀ < r := lt_of_le_of_ne (Nat.find_min' hex ⟨hr.1, hr.2, hfr.1⟩) hne.symm
      exact hfr.2 r₀ (Finset.mem_Icc.mpr ⟨hr₀_spec.1, by omega⟩) hr₀_spec.2.2
    symm; rw [Finset.sum_eq_single r₀]
    · split_ifs; rfl
    · intro r hr hne; split_ifs with h <;> [exact False.elim (huniq r hr hne h); rfl]
    · intro hnot; exact False.elim (hnot hr₀_mem)

private lemma exists_root_outside_windows {k m L : ℕ} (hk : k * (L + 1) < m) (idx : Fin k → ℕ) :
    ∃ c < m, ∀ j : Fin k, c ∉ cyclicWindow m L (idx j) := by
  classical
  let U : Finset ℕ := (Finset.univ : Finset (Fin k)).biUnion fun j ↦ cyclicWindow m L (idx j)
  have hU_card : U.card < m := by
    calc
      U.card ≤ ∑ j : Fin k, (cyclicWindow m L (idx j)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin k, (L + 1) := Finset.sum_le_sum fun j _ ↦ card_cyclicWindow_le m L (idx j)
      _ = k * (L + 1) := by simp
      _ < m := hk
  have hdiff : ((Finset.range m) \ U).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.range m ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega
  obtain ⟨c, hc⟩ := hdiff
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_biUnion] at hc
  exact ⟨c, hc.1, fun j hmem ↦ hc.2 ⟨j, Finset.mem_univ _, hmem⟩⟩

private lemma shifted_window_bounds {m L idx c : ℕ} (hc_lt : c < m)
    (hc : c ∉ cyclicWindow m L idx) :
    let a := (idx + (m - c % m)) % m
    1 ≤ a ∧ a + L < m ∧ ∀ t ≤ L, (idx + t) % m = (c + (a + t)) % m := by
  intro a
  have hm : 0 < m := by omega
  have hcm : c % m = c := Nat.mod_eq_of_lt hc_lt
  have ha_lt : a < m := Nat.mod_lt _ hm
  have ha_mod : (c + a) % m = idx % m := by
    have h1 : (c + (idx + (m - c % m))) % m = (idx + m) % m := by rw [hcm]; congr 1; omega
    rw [Nat.add_mod_mod, h1, Nat.add_mod_right]
  have hcong : ∀ t : ℕ, (idx + t) % m = (c + (a + t)) % m := fun t ↦ by
    calc
      (idx + t) % m = (idx % m + t) % m := (Nat.mod_add_mod idx m t).symm
      _ = ((c + a) % m + t) % m := by rw [ha_mod]
      _ = ((c + a) + t) % m := Nat.mod_add_mod _ m t
      _ = (c + (a + t)) % m := by ring_nf
  have hnot_zero : ∀ t ≤ L, (a + t) % m ≠ 0 := fun t ht hzero ↦ hc (mem_cyclicWindow_iff.mpr
    ⟨t, ht, by rw [hcong t, show c + (a + t) = (a + t) + c by ring, Nat.add_mod, hzero, zero_add,
      Nat.mod_mod, hcm]⟩)
  have ha_pos : 1 ≤ a := by
    by_contra! ha0; exact hnot_zero 0 (Nat.zero_le L) (by simp [show a = 0 by omega])
  have haL_lt : a + L < m := by
    by_contra! haL_ge
    have hL_lt_m : L < m := by
      by_contra! hLm
      let t := (c + m - idx % m) % m
      have hzero : (idx + t) % m = c := by
        have htm : t % m = t := Nat.mod_mod _ _
        calc
          (idx + t) % m = (idx % m + t % m) % m := Nat.add_mod idx t m
          _ = (idx % m + (c + m - idx % m) % m) % m := by rw [htm]
          _ = (idx % m + (c + m - idx % m)) % m := Nat.add_mod_mod _ _ _
          _ = (c + m) % m := by have := Nat.mod_lt idx hm; congr 1; omega
          _ = c := by rw [Nat.add_mod_right, hcm]
      exact hc (mem_cyclicWindow_iff.mpr ⟨t, (Nat.mod_lt _ hm).le.trans hLm, hzero⟩)
    exact hnot_zero (m - a) (by omega) (by rw [show a + (m - a) = m by omega, Nat.mod_self])
  exact ⟨ha_pos, haL_lt, fun t _ ↦ hcong t⟩

private lemma disjoint_linear_windows_order {m L p₁ p₂ : ℕ} (hp₁_le : p₁ + L < m)
    (_hp₂_le : p₂ + L < m) (hlt : p₁ < p₂)
    (hdisj : Disjoint (cyclicWindow m L p₁) (cyclicWindow m L p₂)) :
    p₁ + L < p₂ := by
  by_contra! hle
  exact Finset.disjoint_left.mp hdisj
    (mem_cyclicWindow_iff.mpr ⟨p₂ - p₁, by omega,
      by rw [show p₁ + (p₂ - p₁) = p₂ by omega, Nat.mod_eq_of_lt (by omega)]⟩)
    (mem_cyclicWindow_iff.mpr ⟨0, Nat.zero_le L, by rw [add_zero, Nat.mod_eq_of_lt (by omega)]⟩)

private lemma cyclicWindow_shift {m L idx c : ℕ} (hc_lt : c < m) :
    let a := (idx + (m - c % m)) % m
    cyclicWindow m L idx = (cyclicWindow m L a).image (fun x ↦ (c + x) % m) := by
  intro a
  have hm : 0 < m := by omega
  have hcm : c % m = c := Nat.mod_eq_of_lt hc_lt
  have ha_mod : (c + a) % m = idx % m := by
    have h1 : (c + (idx + (m - c % m))) % m = (idx + m) % m := by rw [hcm]; congr 1; omega
    dsimp only [a]; rw [Nat.add_mod_mod, h1, Nat.add_mod_right]
  have hstep : ∀ t : ℕ, (c + (a + t) % m) % m = (idx + t) % m := fun t ↦ by
    calc
      (c + (a + t) % m) % m = (c + (a + t)) % m := Nat.add_mod_mod _ _ _
      _ = ((c + a) + t) % m := by ring_nf
      _ = ((c + a) % m + t) % m := (Nat.mod_add_mod _ _ _).symm
      _ = (idx % m + t) % m := by rw [ha_mod]
      _ = (idx + t) % m := Nat.mod_add_mod _ _ _
  ext x; simp only [mem_cyclicWindow_iff, Finset.mem_image]
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨(a + t) % m, ⟨t, ht, rfl⟩, h ▸ hstep t⟩,
    fun ⟨y, ⟨t, ht, hy⟩, hx⟩ ↦ ⟨t, ht, hx ▸ hy ▸ (hstep t).symm⟩⟩

private lemma disjoint_shifted_windows {m L idx₁ idx₂ c : ℕ} (hc_lt : c < m)
    (hdisj : Disjoint (cyclicWindow m L idx₁) (cyclicWindow m L idx₂)) :
    Disjoint (cyclicWindow m L ((idx₁ + (m - c % m)) % m))
      (cyclicWindow m L ((idx₂ + (m - c % m)) % m)) := by
  rw [Finset.disjoint_left]; intro y hy₁ hy₂
  exact Finset.disjoint_left.mp hdisj
    (by rw [cyclicWindow_shift (m := m) (L := L) (idx := idx₁) hc_lt]
        exact Finset.mem_image_of_mem _ hy₁)
    (by rw [cyclicWindow_shift (m := m) (L := L) (idx := idx₂) hc_lt]
        exact Finset.mem_image_of_mem _ hy₂)

private lemma isFirstReturnInWindow_linear_iff {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (w : RootedClosedWalk G m) {a r : ℕ} (hr1 : 1 ≤ r) (har : a + r < m) :
    isFirstReturnInWindow w a r ↔
      w.2.val.getVert a = w.2.val.getVert (a + r) ∧
        ∀ t ∈ Finset.Icc 1 (r - 1), w.2.val.getVert a ≠ w.2.val.getVert (a + t) := by
  dsimp only [isFirstReturnInWindow]
  rw [Nat.mod_eq_of_lt (by omega : a < m), Nat.mod_eq_of_lt har]
  refine ⟨fun ⟨heq, hne⟩ ↦ ⟨heq, fun t ht ↦ ?_⟩, fun ⟨heq, hne⟩ ↦ ⟨heq, fun t ht ↦ ?_⟩⟩
  · have htm : a + t < m := by rw [Finset.mem_Icc] at ht; omega
    simpa only [Nat.mod_eq_of_lt htm] using hne t ht
  · have htm : a + t < m := by rw [Finset.mem_Icc] at ht; omega
    simpa only [Nat.mod_eq_of_lt htm] using hne t ht

private lemma isFirstReturnInWindow_shift_iff {V : Type*} {G : SimpleGraph V} {m L idx c r : ℕ}
    (hc_lt : c < m) (hc : c ∉ cyclicWindow m L idx) (hr1 : 1 ≤ r) (hrL : r ≤ L)
    (w : RootedClosedWalk G m) :
    isFirstReturnInWindow w idx r ↔
      isFirstReturnInWindow (cyclicShiftWalkEquiv G m c w) ((idx + (m - c % m)) % m) r := by
  obtain ⟨_, haL, hcong⟩ := shifted_window_bounds hc_lt hc
  let a := (idx + (m - c % m)) % m
  change isFirstReturnInWindow w idx r ↔ isFirstReturnInWindow (cyclicShiftWalkEquiv G m c w) a r
  have haL' : a + L < m := haL
  have har : a + r < m := by omega
  rw [cyclicShiftWalkEquiv_apply, isFirstReturnInWindow_linear_iff _ hr1 har]
  have hshift_t : ∀ t ≤ L, (cyclicShiftWalk w c).2.val.getVert (a + t) =
      w.2.val.getVert ((idx + t) % m) := fun t ht ↦ by
    rw [getVert_cyclicShiftWalk_of_lt w c (by omega), ← hcong t ht]
  have ha_shift : (cyclicShiftWalk w c).2.val.getVert a = w.2.val.getVert (idx % m) := by
    simpa only [add_zero] using hshift_t 0 (Nat.zero_le L)
  dsimp only [isFirstReturnInWindow]
  rw [ha_shift, hshift_t r hrL]
  refine ⟨fun ⟨heq, hne⟩ ↦ ⟨heq, fun t ht ↦ ?_⟩, fun ⟨heq, hne⟩ ↦ ⟨heq, fun t ht ↦ ?_⟩⟩
  · rw [hshift_t t ((Finset.mem_Icc.mp ht).2.trans (Nat.sub_le r 1 |>.trans hrL))]; exact hne t ht
  · have h0 := hne t ht
    rwa [hshift_t t ((Finset.mem_Icc.mp ht).2.trans (Nat.sub_le r 1 |>.trans hrL))] at h0

private def FirstReturnWalk {V : Type*} (G : SimpleGraph V) (o : V) (r : ℕ) : Type _ :=
  {q : WalkOfLength G o o r // isFirstReturn q.val}

private lemma card_firstReturnWalk_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D)
    (hvt : G.IsVertexTransitive) (o u : V) (hacyc : ¬ G.IsAcyclic) {r : ℕ} (hr : r < G.girth)
    [DecidablePred fun w : WalkOfLength G u u r ↦ isFirstReturn w.val] :
    ((Finset.univ.filter fun w : WalkOfLength G u u r ↦ isFirstReturn w.val).card : ℝ) =
      (D : ℝ) ^ r * treeFirstReturnProb D r := by
  have h1 : ((Finset.univ.filter fun w : WalkOfLength G u u r ↦
      isFirstReturn w.val).card : ℝ) / (D : ℝ) ^ r = firstReturnProb G u D r := by
    rw [firstReturnProb_def]
  have h2 : firstReturnProb G u D r = treeFirstReturnProb D r := by
    rw [firstReturnProb_eq_of_isVertexTransitive hvt u o D r,
      firstReturnProb_eq_treeFirstReturnProb_of_lt_girth hreg hD o hacyc hr]
  have hDr : (D : ℝ) ^ r ≠ 0 := by positivity
  rw [← h2, ← h1]; field_simp [hDr]

private def ValidSegs (m : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | [(p, r)] => 1 ≤ r ∧ p + r < m
  | (p₁, r₁) :: (p₂, r₂) :: rest =>
      1 ≤ r₁ ∧ p₁ + r₁ < p₂ ∧ ValidSegs m ((p₂, r₂) :: rest)

private lemma validSegs_last_lt {m : ℕ} :
    ∀ {segs : List (ℕ × ℕ)} (_h : ValidSegs m segs) {x : ℕ × ℕ}, x ∈ segs → 1 ≤ x.2 ∧ x.1 + x.2 < m
  | [], _, _, hx => by simp at hx
  | [(_, _)], h, x, hx => by simp only [List.mem_singleton] at hx; subst hx; exact h
  | (p₁, r₁) :: (p₂, r₂) :: rest, h, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · have h2 := validSegs_last_lt h.2.2 (x := (p₂, r₂)) List.mem_cons_self
        have hlt2 : p₁ + r₁ < p₂ := h.2.1; have hp2m : p₂ + r₂ < m := h2.2
        have hr2 : 1 ≤ r₂ := h2.1; exact ⟨h.1, by omega⟩
      · exact validSegs_last_lt h.2.2 hx'

private lemma validSegs_prefix {m p₁ r₁ : ℕ} {segs : List (ℕ × ℕ)}
    (h : ValidSegs m (segs ++ [(p₁, r₁)])) : ValidSegs (m - r₁) segs := by
  have hlast := validSegs_last_lt h (x := (p₁, r₁)) (by simp)
  induction segs with
  | nil => simp [ValidSegs]
  | cons hd tl ih =>
    rcases hd with ⟨q, s⟩
    cases tl with
    | nil => simp only [List.singleton_append, ValidSegs] at h ⊢; exact ⟨h.1, by omega⟩
    | cons hd₂ tl₂ =>
      rcases hd₂ with ⟨q₂, s₂⟩; simp only [List.cons_append, ValidSegs] at h ⊢
      exact ⟨h.1, h.2.1, ih h.2.2⟩

private lemma validSegs_tail {m : ℕ} {a : ℕ × ℕ} {l : List (ℕ × ℕ)} (h : ValidSegs m (a :: l)) :
    ValidSegs m l := by
  cases l with | nil => simp [ValidSegs] | cons _ _ => exact h.2.2

private def HasSegsFirstReturn {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (w : RootedClosedWalk G m) (segs : List (ℕ × ℕ)) : Prop :=
  ∀ x ∈ segs, w.2.val.getVert x.1 = w.2.val.getVert (x.1 + x.2) ∧
    ∀ t ∈ Finset.Icc 1 (x.2 - 1), w.2.val.getVert x.1 ≠ w.2.val.getVert (x.1 + t)

private lemma hasSegsFirstReturn_append {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {w : RootedClosedWalk G m} {segs₁ segs₂ : List (ℕ × ℕ)} :
    HasSegsFirstReturn w (segs₁ ++ segs₂) ↔
      HasSegsFirstReturn w segs₁ ∧ HasSegsFirstReturn w segs₂ := by
  simp only [HasSegsFirstReturn, List.mem_append]
  exact ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩,
    fun ⟨h1, h2⟩ x hx ↦ hx.elim (h1 x) (h2 x)⟩

private lemma walk_append_getVert_le_raw {V : Type*} {G : SimpleGraph V} {u x v : V}
    {p₁ : G.Walk u x} {p₂ : G.Walk x v} {a j : ℕ} (ha : p₁.length = a) (hj : j ≤ a) :
    (p₁.append p₂).getVert j = p₁.getVert j := by
  rw [SimpleGraph.Walk.getVert_append', ite_eq_left_iff.mpr]
  intro hlt; rw [ha] at hlt; exact False.elim (hlt hj)

private lemma walk_append_getVert_add_raw {V : Type*} {G : SimpleGraph V} {u x v : V}
    {p₁ : G.Walk u x} {p₂ : G.Walk x v} {a : ℕ} (ha : p₁.length = a) (j : ℕ) :
    (p₁.append p₂).getVert (a + j) = p₂.getVert j := by
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [add_zero, walk_append_getVert_le_raw ha le_rfl]
    exact (congrArg p₁.getVert ha.symm).trans (p₁.getVert_length.trans p₂.getVert_zero.symm)
  · rw [SimpleGraph.Walk.getVert_append', ite_eq_right_iff.mpr]
    · rw [ha, Nat.add_sub_cancel_left]
    · intro hle; rw [ha] at hle; omega

private lemma take_drop_end_eq {V : Type*} {G : SimpleGraph V} {v : V} {m : ℕ}
    (w : WalkOfLength G v v m) {p r : ℕ} (hpr : p + r < m)
    (hret : w.val.getVert p = w.val.getVert (p + r)) :
    ((w.val.drop p).take r).getVert ((w.val.drop p).take r).length = w.val.getVert p := by
  rw [SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length, w.length_val,
    Nat.min_eq_left (by omega), SimpleGraph.Walk.take_getVert, Nat.min_self,
    SimpleGraph.Walk.drop_getVert]
  exact hret.symm

private def deleteOneLoopFst {V : Type*} {G : SimpleGraph V} {m p r : ℕ} (hpr : p + r < m)
    (w : {w : RootedClosedWalk G m //
      w.2.val.getVert p = w.2.val.getVert (p + r) ∧
      ∀ t ∈ Finset.Icc 1 (r - 1), w.2.val.getVert p ≠ w.2.val.getVert (p + t)}) :
    RootedClosedWalk G (m - r) :=
  let v := w.1.1; let u := w.1.2.val.getVert p
  let p₁ : WalkOfLength G v u p := WalkOfLength.mk (w.1.2.val.take p)
    (by rw [SimpleGraph.Walk.take_length, w.1.2.length_val, Nat.min_eq_left (by omega)])
  let p₂ : WalkOfLength G u v (m - (p + r)) :=
    WalkOfLength.mk ((w.1.2.val.drop (p + r)).copy w.2.1.symm rfl)
      (by rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length, w.1.2.length_val])
  ⟨v, WalkOfLength.mk (p₁.val.append p₂.val)
    (by rw [SimpleGraph.Walk.length_append, p₁.length_val, p₂.length_val]; omega)⟩

private lemma getVert_deleteOneLoopFst {V : Type*} {G : SimpleGraph V} {m p r : ℕ}
    (hpr : p + r < m)
    (w : {w : RootedClosedWalk G m //
      w.2.val.getVert p = w.2.val.getVert (p + r) ∧
      ∀ t ∈ Finset.Icc 1 (r - 1), w.2.val.getVert p ≠ w.2.val.getVert (p + t)})
    (j : ℕ) :
    (deleteOneLoopFst hpr w).2.val.getVert j =
      if j < p then w.1.2.val.getVert j else w.1.2.val.getVert (r + j) := by
  dsimp only [deleteOneLoopFst]; rw [WalkOfLength.val_mk]
  by_cases hjp : j < p
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hjp)),
      walk_append_getVert_le_raw (WalkOfLength.length_val _) hjp.le, WalkOfLength.val_mk,
      SimpleGraph.Walk.take_getVert, Nat.min_eq_right hjp.le]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hjp h)), show j = p + (j - p) by omega,
      walk_append_getVert_add_raw (WalkOfLength.length_val _) (j - p), WalkOfLength.val_mk,
      SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert]
    congr 1; omega

private lemma getVert_deleteOneLoopFst_at {V : Type*} {G : SimpleGraph V} {m p r : ℕ}
    (hpr : p + r < m)
    (w : {w : RootedClosedWalk G m //
      w.2.val.getVert p = w.2.val.getVert (p + r) ∧
      ∀ t ∈ Finset.Icc 1 (r - 1), w.2.val.getVert p ≠ w.2.val.getVert (p + t)}) :
    (deleteOneLoopFst hpr w).2.val.getVert p = w.1.2.val.getVert p := by
  rw [getVert_deleteOneLoopFst, ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_irrefl p h))]
  exact (congrArg w.1.2.val.getVert (Nat.add_comm r p)).trans w.2.1.symm

private def deleteOneLoopLoop {V : Type*} {G : SimpleGraph V} {m p r : ℕ} (hr1 : 1 ≤ r)
    (hpr : p + r < m)
    (w : {w : RootedClosedWalk G m //
      w.2.val.getVert p = w.2.val.getVert (p + r) ∧
      ∀ t ∈ Finset.Icc 1 (r - 1), w.2.val.getVert p ≠ w.2.val.getVert (p + t)}) :
    FirstReturnWalk G (w.1.2.val.getVert p) r :=
  let u := w.1.2.val.getVert p
  let q : G.Walk u u := ((w.1.2.val.drop p).take r).copy rfl
    (((w.1.2.val.drop p).take r).getVert_length.symm.trans (take_drop_end_eq w.1.2 hpr w.2.1))
  let q' : WalkOfLength G u u r := WalkOfLength.mk q
    (by rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
      SimpleGraph.Walk.drop_length, w.1.2.length_val]; omega)
  have hq_fr : isFirstReturn q'.val := by
    rw [isFirstReturn_def]
    refine ⟨by rw [q'.length_val]; exact hr1, fun k hk1 hkr ↦ ?_⟩
    rw [q'.length_val] at hkr; dsimp only [q', q]
    rw [WalkOfLength.val_mk, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert,
      Nat.min_eq_right hkr.le, SimpleGraph.Walk.drop_getVert]
    exact (w.2.2 k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)).symm
  ⟨q', hq_fr⟩

private def deleteOneLoopTo {V : Type*} {G : SimpleGraph V} {m p r : ℕ} (hr1 : 1 ≤ r)
    (hpr : p + r < m)
    (w : {w : RootedClosedWalk G m //
      w.2.val.getVert p = w.2.val.getVert (p + r) ∧
      ∀ t ∈ Finset.Icc 1 (r - 1), w.2.val.getVert p ≠ w.2.val.getVert (p + t)}) :
    (w' : RootedClosedWalk G (m - r)) × FirstReturnWalk G (w'.2.val.getVert p) r :=
  ⟨deleteOneLoopFst hpr w,
    Equiv.cast (congrArg (fun x ↦ FirstReturnWalk G x r) (getVert_deleteOneLoopFst_at hpr w).symm)
      (deleteOneLoopLoop hr1 hpr w)⟩

private def deleteOneLoopFrom {V : Type*} {G : SimpleGraph V} {m p r : ℕ} (hpr : p + r < m)
    (x : (w' : RootedClosedWalk G (m - r)) × FirstReturnWalk G (w'.2.val.getVert p) r) :
    {w : RootedClosedWalk G m //
      w.2.val.getVert p = w.2.val.getVert (p + r) ∧
      ∀ t ∈ Finset.Icc 1 (r - 1), w.2.val.getVert p ≠ w.2.val.getVert (p + t)} :=
  let w' := x.1; let q := x.2; let v := w'.1; let u := w'.2.val.getVert p
  let q' : WalkOfLength G u u r := q.1
  let p₁ : WalkOfLength G v u p := WalkOfLength.mk (w'.2.val.take p)
    (by rw [SimpleGraph.Walk.take_length, w'.2.length_val, Nat.min_eq_left (by omega)])
  let p₂ : WalkOfLength G u v (m - (p + r)) := WalkOfLength.mk (w'.2.val.drop p)
    (by rw [SimpleGraph.Walk.drop_length, w'.2.length_val]; omega)
  let hlen12 : (p₁.val.append q'.val).length = p + r := by
    rw [SimpleGraph.Walk.length_append, p₁.length_val, q'.length_val]
  let w : RootedClosedWalk G m :=
    ⟨v, WalkOfLength.mk ((p₁.val.append q'.val).append p₂.val)
      (by rw [SimpleGraph.Walk.length_append, hlen12, p₂.length_val]; omega)⟩
  have hw_p : w.2.val.getVert p = u := by
    dsimp only [w]
    rw [WalkOfLength.val_mk, walk_append_getVert_le_raw hlen12 (by omega),
      walk_append_getVert_le_raw p₁.length_val le_rfl]
    exact (p₁.val.getVert_length.symm.trans (congrArg p₁.val.getVert p₁.length_val)).symm
  have hw_pr : w.2.val.getVert (p + r) = u := by
    dsimp only [w]; rw [WalkOfLength.val_mk]
    have h0 : ((p₁.val.append q'.val).append p₂.val).getVert (p + r + 0) = u := by
      rw [walk_append_getVert_add_raw hlen12 0]; exact p₂.val.getVert_zero
    simpa only [Nat.add_zero] using h0
  have hfr : ∀ t ∈ Finset.Icc 1 (r - 1), w.2.val.getVert p ≠ w.2.val.getVert (p + t) := by
    intro t ht; rw [Finset.mem_Icc] at ht
    have hwt : w.2.val.getVert (p + t) = q'.val.getVert t := by
      dsimp only [w]
      rw [WalkOfLength.val_mk, walk_append_getVert_le_raw hlen12 (by omega),
        walk_append_getVert_add_raw p₁.length_val t]
    rw [hw_p, hwt]
    exact ((isFirstReturn_def q'.val).mp q.2).2 t ht.1 (by rw [q'.length_val]; omega) |>.symm
  ⟨w, hw_p.trans hw_pr.symm, hfr⟩

private lemma getVert_equivCast_firstReturnWalk {V : Type*} {G : SimpleGraph V} {r : ℕ}
    {y z : V} (hyz : y = z) (a : FirstReturnWalk G y r) (j : ℕ) :
    ((Equiv.cast (congrArg (fun x ↦ FirstReturnWalk G x r) hyz) a).1 :
      WalkOfLength G z z r).val.getVert j = a.1.val.getVert j := by
  subst hyz; rfl

private lemma getVert_deleteOneLoopTo_snd {V : Type*} {G : SimpleGraph V} {m p r : ℕ}
    (hr1 : 1 ≤ r) (hpr : p + r < m)
    (w : {w : RootedClosedWalk G m //
      w.2.val.getVert p = w.2.val.getVert (p + r) ∧
      ∀ t ∈ Finset.Icc 1 (r - 1), w.2.val.getVert p ≠ w.2.val.getVert (p + t)})
    {j : ℕ} (hj : j ≤ r) :
    (deleteOneLoopTo hr1 hpr w).2.1.val.getVert j = w.1.2.val.getVert (p + j) := by
  change ((Equiv.cast (congrArg (fun x ↦ FirstReturnWalk G x r)
    (getVert_deleteOneLoopFst_at hpr w).symm) (deleteOneLoopLoop hr1 hpr w)).1 :
      WalkOfLength G _ _ r).val.getVert j = _
  rw [getVert_equivCast_firstReturnWalk (getVert_deleteOneLoopFst_at hpr w).symm]
  dsimp only [deleteOneLoopLoop]
  rw [WalkOfLength.val_mk, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert,
    Nat.min_eq_right hj, SimpleGraph.Walk.drop_getVert]

private lemma getVert_deleteOneLoopFrom {V : Type*} {G : SimpleGraph V} {m p r : ℕ}
    (hpr : p + r < m)
    (x : (w' : RootedClosedWalk G (m - r)) × FirstReturnWalk G (w'.2.val.getVert p) r)
    (j : ℕ) :
    (deleteOneLoopFrom hpr x).1.2.val.getVert j =
      if j < p then x.1.2.val.getVert j
      else if j < p + r then x.2.1.val.getVert (j - p)
      else x.1.2.val.getVert (j - r) := by
  rcases x with ⟨w', q⟩
  dsimp only [deleteOneLoopFrom]; rw [WalkOfLength.val_mk]
  set p₁ : WalkOfLength G w'.1 (w'.2.val.getVert p) p := WalkOfLength.mk (w'.2.val.take p)
    (by rw [SimpleGraph.Walk.take_length, w'.2.length_val, Nat.min_eq_left (by omega)])
  set p₂ : WalkOfLength G (w'.2.val.getVert p) w'.1 (m - (p + r)) :=
    WalkOfLength.mk (w'.2.val.drop p)
      (by rw [SimpleGraph.Walk.drop_length, w'.2.length_val]; omega)
  have h12 : (p₁.val.append q.1.val).length = p + r := by
    rw [SimpleGraph.Walk.length_append, p₁.length_val, q.1.length_val]
  by_cases hjp : j < p
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hjp)),
      walk_append_getVert_le_raw h12 (by omega), walk_append_getVert_le_raw p₁.length_val hjp.le]
    dsimp only [p₁]
    rw [WalkOfLength.val_mk, SimpleGraph.Walk.take_getVert, Nat.min_eq_right hjp.le]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hjp h))]
    by_cases hjpr : j < p + r
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hjpr)),
        walk_append_getVert_le_raw h12 hjpr.le, show j = p + (j - p) by omega,
        walk_append_getVert_add_raw p₁.length_val (j - p)]
      congr 1; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hjpr h)),
        show j = (p + r) + (j - (p + r)) by omega,
        walk_append_getVert_add_raw h12 (j - (p + r))]
      dsimp only [p₂]; rw [WalkOfLength.val_mk, SimpleGraph.Walk.drop_getVert]; congr 1; omega

private lemma firstReturnWalk_eq_of_getVert {V : Type*} {G : SimpleGraph V} {u v : V} {r : ℕ}
    (huv : u = v) (a : FirstReturnWalk G u r) (b : FirstReturnWalk G v r)
    (hget : ∀ j ≤ r, a.1.val.getVert j = b.1.val.getVert j) : HEq a b := by
  subst huv
  exact heq_of_eq (Subtype.ext (WalkOfLength.ext (SimpleGraph.Walk.ext_getVert_le_length
    (a.1.length_val.trans b.1.length_val.symm) fun j hj ↦
      hget j (by rw [a.1.length_val] at hj; exact hj))))

private lemma deleteOneLoop_left_inv {V : Type*} {G : SimpleGraph V} {m p r : ℕ} (hr1 : 1 ≤ r)
    (hpr : p + r < m)
    (w : {w : RootedClosedWalk G m //
      w.2.val.getVert p = w.2.val.getVert (p + r) ∧
      ∀ t ∈ Finset.Icc 1 (r - 1), w.2.val.getVert p ≠ w.2.val.getVert (p + t)}) :
    deleteOneLoopFrom hpr (deleteOneLoopTo hr1 hpr w) = w := by
  apply Subtype.ext; refine rootedClosedWalk_ext_getVert rfl fun j _ ↦ ?_
  rw [getVert_deleteOneLoopFrom hpr _ j]
  change (if j < p then (deleteOneLoopFst hpr w).2.val.getVert j
    else if j < p + r then (deleteOneLoopTo hr1 hpr w).2.1.val.getVert (j - p)
    else (deleteOneLoopFst hpr w).2.val.getVert (j - r)) = _
  split_ifs with hjp hjpr
  · rw [getVert_deleteOneLoopFst hpr w j, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hjp))]
  · rw [getVert_deleteOneLoopTo_snd hr1 hpr w (by omega)]; congr 1; omega
  · rw [getVert_deleteOneLoopFst hpr w (j - r), ite_eq_right_iff.mpr (fun h ↦ by omega)]
    congr 1; omega

private lemma deleteOneLoop_right_inv {V : Type*} {G : SimpleGraph V} {m p r : ℕ} (hr1 : 1 ≤ r)
    (hpr : p + r < m)
    (x : (w' : RootedClosedWalk G (m - r)) × FirstReturnWalk G (w'.2.val.getVert p) r) :
    deleteOneLoopTo hr1 hpr (deleteOneLoopFrom hpr x) = x := by
  rcases x with ⟨w', q⟩
  have hw'_eq : (deleteOneLoopTo hr1 hpr (deleteOneLoopFrom hpr ⟨w', q⟩)).1 = w' := by
    refine rootedClosedWalk_ext_getVert rfl fun j _ ↦ ?_
    change (deleteOneLoopFst hpr (deleteOneLoopFrom hpr ⟨w', q⟩)).2.val.getVert j = _
    rw [getVert_deleteOneLoopFst hpr _ j]
    split_ifs with hjp
    · rw [getVert_deleteOneLoopFrom hpr _ j, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hjp))]
    · rw [getVert_deleteOneLoopFrom hpr _ (r + j),
        ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
      congr 1; omega
  refine Sigma.ext hw'_eq (firstReturnWalk_eq_of_getVert (by rw [hw'_eq]) _ _ fun j hj ↦ ?_)
  rw [getVert_deleteOneLoopTo_snd hr1 hpr _ hj, getVert_deleteOneLoopFrom hpr _ (p + j)]
  by_cases hjr : j < r
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ by omega)]
    congr 1; omega
  · have hj_eq : j = r := by omega
    subst hj_eq
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
      Nat.add_sub_cancel]
    exact (q.1.val.getVert_length.symm.trans (congrArg q.1.val.getVert q.1.length_val))

private def deleteOneLoopEquiv {V : Type*} (G : SimpleGraph V) (m p r : ℕ) (hr1 : 1 ≤ r)
    (hpr : p + r < m) :
    {w : RootedClosedWalk G m //
      w.2.val.getVert p = w.2.val.getVert (p + r) ∧
      ∀ t ∈ Finset.Icc 1 (r - 1), w.2.val.getVert p ≠ w.2.val.getVert (p + t)} ≃
      (w' : RootedClosedWalk G (m - r)) × FirstReturnWalk G (w'.2.val.getVert p) r where
  toFun := deleteOneLoopTo hr1 hpr; invFun := deleteOneLoopFrom hpr
  left_inv := deleteOneLoop_left_inv hr1 hpr; right_inv := deleteOneLoop_right_inv hr1 hpr

private lemma deleteOneLoopEquiv_preserve_prefix {V : Type*} (G : SimpleGraph V) (m p r : ℕ)
    (hr1 : 1 ≤ r) (hpr : p + r < m)
    (w : {w : RootedClosedWalk G m //
      w.2.val.getVert p = w.2.val.getVert (p + r) ∧
      ∀ t ∈ Finset.Icc 1 (r - 1), w.2.val.getVert p ≠ w.2.val.getVert (p + t)})
    {k : ℕ} (hk : k ≤ p) :
    ((deleteOneLoopEquiv G m p r hr1 hpr w).1).2.val.getVert k = w.1.2.val.getVert k := by
  change (deleteOneLoopFst hpr w).2.val.getVert k = w.1.2.val.getVert k
  rw [getVert_deleteOneLoopFst hpr w k]
  rcases lt_or_eq_of_le hk with hlt | rfl
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_irrefl k h))]
    exact (congrArg w.1.2.val.getVert (Nat.add_comm r k)).trans w.2.1.symm

private lemma validSegs_init_lt {m p r : ℕ} :
    ∀ {segs : List (ℕ × ℕ)} (_h : ValidSegs m (segs ++ [(p, r)])) {y : ℕ × ℕ},
      y ∈ segs → y.1 + y.2 ≤ p := by
  intro segs h y hy
  induction segs with
  | nil => simp at hy
  | cons hd tl ih =>
    rcases hd with ⟨q, s⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · clear ih
      induction tl generalizing q s with
      | nil => simp only [List.singleton_append, ValidSegs] at h; exact h.2.1.le
      | cons hd₂ tl₂ ihtl =>
        rcases hd₂ with ⟨q₂, s₂⟩; simp only [List.cons_append, ValidSegs] at h
        have h1 := ihtl (q := q₂) (s := s₂) h.2.2 List.mem_cons_self
        have h3 := h.2.1; omega
    · exact ih (validSegs_tail h) hy'

private lemma card_hasSegsFirstReturn {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D)
    (hvt : G.IsVertexTransitive) (o : V) (hacyc : ¬ G.IsAcyclic) (L : ℕ) (hLg : L < G.girth) :
    ∀ (segs : List (ℕ × ℕ)) (m : ℕ)
      [DecidablePred fun w : RootedClosedWalk G m ↦ HasSegsFirstReturn w segs],
      ValidSegs m segs → (∀ x ∈ segs, x.2 ≤ L) →
      ((Finset.univ.filter fun w : RootedClosedWalk G m ↦ HasSegsFirstReturn w segs).card : ℝ) =
        (Fintype.card (RootedClosedWalk G (m - (segs.map Prod.snd).sum)) : ℝ) *
          ((D : ℝ) ^ (segs.map Prod.snd).sum *
            (segs.map (fun x ↦ treeFirstReturnProb D x.2)).prod) := by
  classical
  intro segs; refine List.reverseRecOn segs ?_ ?_
  · intro m _ _ _
    have hfilt : (Finset.univ.filter fun w : RootedClosedWalk G m ↦ HasSegsFirstReturn w []) =
        Finset.univ := by ext w; simp [HasSegsFirstReturn]
    rw [hfilt, Finset.card_univ]; simp
  · intro segs_init x ih m hdec hvalid hleL
    rcases x with ⟨p, r⟩
    have hlast := validSegs_last_lt hvalid (x := (p, r)) (by simp)
    have hr1 : 1 ≤ r := hlast.1; have hpr : p + r < m := hlast.2
    have hrL : r ≤ L := hleL (p, r) (by simp)
    have hinit_valid : ValidSegs (m - r) segs_init := validSegs_prefix hvalid
    have hinit_leL : ∀ y ∈ segs_init, y.2 ≤ L := fun y hy ↦ hleL y (by simp [hy])
    have hinit_lt_p : ∀ y ∈ segs_init, y.1 + y.2 ≤ p := fun y hy ↦ validSegs_init_lt hvalid hy
    let P_last := {w : RootedClosedWalk G m //
      w.2.val.getVert p = w.2.val.getVert (p + r) ∧
      ∀ t ∈ Finset.Icc 1 (r - 1), w.2.val.getVert p ≠ w.2.val.getVert (p + t)}
    have hpres : ∀ (w : P_last), HasSegsFirstReturn w.1 segs_init ↔
        HasSegsFirstReturn (deleteOneLoopEquiv G m p r hr1 hpr w).1 segs_init := fun w ↦ by
      refine ⟨fun hw y hy ↦ ?_, fun hw y hy ↦ ?_⟩
      · have h0 := hw y hy; have hyp := hinit_lt_p y hy
        rw [deleteOneLoopEquiv_preserve_prefix G m p r hr1 hpr w (by omega),
          deleteOneLoopEquiv_preserve_prefix G m p r hr1 hpr w hyp]
        exact ⟨h0.1, fun t ht ↦ by
          rw [deleteOneLoopEquiv_preserve_prefix G m p r hr1 hpr w
            (by rw [Finset.mem_Icc] at ht; omega)]
          exact h0.2 t ht⟩
      · have h0 := hw y hy; have hyp := hinit_lt_p y hy
        rw [deleteOneLoopEquiv_preserve_prefix G m p r hr1 hpr w (by omega),
          deleteOneLoopEquiv_preserve_prefix G m p r hr1 hpr w hyp] at h0
        exact ⟨h0.1, fun t ht ↦ by
          have h1 := h0.2 t ht
          rwa [deleteOneLoopEquiv_preserve_prefix G m p r hr1 hpr w
            (by rw [Finset.mem_Icc] at ht; omega)] at h1⟩
    have hs1 :
        {w : RootedClosedWalk G m // HasSegsFirstReturn w (segs_init ++ [(p, r)])} ≃
          {w : P_last //
            HasSegsFirstReturn ((deleteOneLoopEquiv G m p r hr1 hpr w).1) segs_init} :=
      { toFun := fun ⟨w, hw⟩ ↦ by
          rw [hasSegsFirstReturn_append] at hw; have hpr_fr := hw.2 (p, r) (by simp)
          exact ⟨⟨w, hpr_fr⟩, (hpres ⟨w, hpr_fr⟩).mp hw.1⟩
        invFun := fun ⟨⟨w, hpr_fr⟩, hinit⟩ ↦
          ⟨w, hasSegsFirstReturn_append.mpr ⟨(hpres ⟨w, hpr_fr⟩).mpr hinit, fun z hz ↦ by
            simp only [List.mem_singleton] at hz; subst hz; exact hpr_fr⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    have hs2 :
        {w : P_last // HasSegsFirstReturn ((deleteOneLoopEquiv G m p r hr1 hpr w).1) segs_init} ≃
          (w' : {w' : RootedClosedWalk G (m - r) // HasSegsFirstReturn w' segs_init}) ×
            FirstReturnWalk G (w'.1.2.val.getVert p) r :=
      { toFun := fun ⟨w, hw⟩ ↦ let pr := deleteOneLoopEquiv G m p r hr1 hpr w; ⟨⟨pr.1, hw⟩, pr.2⟩
        invFun := fun ⟨⟨w', hw'⟩, q⟩ ↦
          ⟨(deleteOneLoopEquiv G m p r hr1 hpr).symm ⟨w', q⟩, by
            rw [(deleteOneLoopEquiv G m p r hr1 hpr).apply_symm_apply]; exact hw'⟩
        left_inv := fun ⟨w, _⟩ ↦ Subtype.ext ((deleteOneLoopEquiv G m p r hr1 hpr).left_inv w)
        right_inv := fun ⟨⟨w', _⟩, q⟩ ↦ by
          have h := (deleteOneLoopEquiv G m p r hr1 hpr).apply_symm_apply ⟨w', q⟩
          refine Sigma.ext (Subtype.ext (congrArg Sigma.fst h)) ?_
          have h_snd : HEq (deleteOneLoopEquiv G m p r hr1 hpr
              ((deleteOneLoopEquiv G m p r hr1 hpr).symm ⟨w', q⟩)).2 q := by rw [h]
          exact h_snd }
    have hcard_12 :
        (Finset.univ.filter fun w : RootedClosedWalk G m ↦
            HasSegsFirstReturn w (segs_init ++ [(p, r)])).card =
          ∑ w' ∈ Finset.univ.filter (fun w' : RootedClosedWalk G (m - r) ↦
              HasSegsFirstReturn w' segs_init),
            (Finset.univ.filter fun q : WalkOfLength G (w'.2.val.getVert p)
                (w'.2.val.getVert p) r ↦ isFirstReturn q.val).card := by
      let instFR : ∀ w' : {w' : RootedClosedWalk G (m - r) // HasSegsFirstReturn w' segs_init},
          Fintype (FirstReturnWalk G (w'.1.2.val.getVert p) r) := fun _ ↦ Subtype.fintype _
      let instSig : Fintype
          ((w' : {w' : RootedClosedWalk G (m - r) // HasSegsFirstReturn w' segs_init}) ×
            FirstReturnWalk G (w'.1.2.val.getVert p) r) := Sigma.instFintype
      have hcongr := @Fintype.card_congr _ _ _ instSig (hs1.trans hs2)
      rw [Fintype.card_sigma] at hcongr
      rw [← Fintype.card_subtype (fun w : RootedClosedWalk G m ↦
        HasSegsFirstReturn w (segs_init ++ [(p, r)])), hcongr]
      have hsum_sub :
          (∑ w' : {w' : RootedClosedWalk G (m - r) // HasSegsFirstReturn w' segs_init},
            @Fintype.card (FirstReturnWalk G (w'.1.2.val.getVert p) r) (instFR w')) =
          ∑ w' : {w' : RootedClosedWalk G (m - r) // HasSegsFirstReturn w' segs_init},
            (Finset.univ.filter fun q : WalkOfLength G (w'.1.2.val.getVert p)
              (w'.1.2.val.getVert p) r ↦ isFirstReturn q.val).card :=
        Finset.sum_congr rfl fun w' _ ↦
          Fintype.card_subtype (fun q : WalkOfLength G (w'.1.2.val.getVert p)
            (w'.1.2.val.getVert p) r ↦ isFirstReturn q.val)
      rw [hsum_sub]
      let s := Finset.univ.filter fun w' : RootedClosedWalk G (m - r) ↦
        HasSegsFirstReturn w' segs_init
      let f : RootedClosedWalk G (m - r) → ℕ := fun w' ↦
        (Finset.univ.filter fun q : WalkOfLength G (w'.2.val.getVert p)
          (w'.2.val.getVert p) r ↦ isFirstReturn q.val).card
      rw [← Finset.sum_coe_sort s f]
      exact Finset.sum_bij (fun x _ ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun y : ↥s ↦ y.1) h))
        (fun y _ ↦ ⟨⟨y.1, (Finset.mem_filter.mp y.2).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    have hcard_eq_real :
        ((Finset.univ.filter fun w : RootedClosedWalk G m ↦
            HasSegsFirstReturn w (segs_init ++ [(p, r)])).card : ℝ) =
          ((Finset.univ.filter fun w' : RootedClosedWalk G (m - r) ↦
            HasSegsFirstReturn w' segs_init).card : ℝ) *
            ((D : ℝ) ^ r * treeFirstReturnProb D r) := by
      rw [hcard_12, Nat.cast_sum]
      calc
        _ = ∑ _w' ∈ Finset.univ.filter (fun w' : RootedClosedWalk G (m - r) ↦
              HasSegsFirstReturn w' segs_init), (D : ℝ) ^ r * treeFirstReturnProb D r :=
            Finset.sum_congr rfl fun w' _ ↦
              card_firstReturnWalk_eq hreg hD hvt o (w'.2.val.getVert p) hacyc (hrL.trans_lt hLg)
        _ = _ := by simp
    rw [hcard_eq_real, ih (m - r) hinit_valid hinit_leL]
    have hsum_eq : m - ((segs_init ++ [(p, r)]).map Prod.snd).sum =
        (m - r) - (segs_init.map Prod.snd).sum := by
      simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]; omega
    have hpow_eq : (D : ℝ) ^ ((segs_init ++ [(p, r)]).map Prod.snd).sum =
        (D : ℝ) ^ (segs_init.map Prod.snd).sum * (D : ℝ) ^ r := by
      simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, pow_add]
    have hprod_eq : ((segs_init ++ [(p, r)]).map (fun x ↦ treeFirstReturnProb D x.2)).prod =
        (segs_init.map (fun x ↦ treeFirstReturnProb D x.2)).prod * treeFirstReturnProb D r := by
      simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
    rw [hsum_eq, hpow_eq, hprod_eq]; ring

private lemma validSegs_ofFn {m L : ℕ} :
    ∀ (n : ℕ) (f : Fin n → ℕ × ℕ),
      (∀ u : Fin n, 1 ≤ (f u).2 ∧ (f u).1 + L < m ∧ (f u).2 ≤ L) →
      (∀ u v : Fin n, u < v → (f u).1 + L < (f v).1) → ValidSegs m (List.ofFn f)
  | 0, _, _, _ => by simp [ValidSegs]
  | 1, f, h1, _ => by
      simp only [List.ofFn_succ, List.ofFn_zero, ValidSegs]
      exact ⟨(h1 0).1, by have := (h1 0).2.1; have := (h1 0).2.2; omega⟩
  | n + 2, f, h1, h2 => by
      rw [List.ofFn_succ, List.ofFn_succ]
      have hlt0 : (f 0).1 + (f 0).2 < (f (Fin.succ 0)).1 := by
        have hlt := h2 0 (Fin.succ 0) (by simp); have := (h1 0).2.2; omega
      have htail : ValidSegs m (List.ofFn (fun i : Fin (n + 1) ↦ f i.succ)) :=
        validSegs_ofFn (n + 1) (fun i ↦ f i.succ) (fun i ↦ h1 i.succ)
          (fun u v huv ↦ h2 u.succ v.succ (Fin.succ_lt_succ_iff.mpr huv))
      rw [List.ofFn_succ] at htail; exact ⟨(h1 0).1, hlt0, htail⟩

/-- Exact loop-deletion identity Lemma `lem:looperasure` (`\label{lem:looperasure}`,
`\label{eq:looperasure}`): for any finite $D$-regular vertex-transitive non-acyclic graph with
$1 \le D$, even bridge length $m > 0$, $L < G.\mathrm{girth}$, $k (L + 1) < m$, and indices
`idx : Fin k → ℕ` whose cyclic windows $\{i_j, i_j + 1, \ldots, i_j + L\} \pmod m$ are pairwise
disjoint,
$\mathbb{E}^{\mathrm{br}}_{N,m}\bigl[\prod_{j=1}^k Q_{i_j}\bigr]
  = \sum_{A \subseteq [k]} (-1)^{|A|} \sum_{r : A \to [1, L]}
    \bigl(\prod_{j \in A} f_{\mathbb{T}}(r_j)\bigr) \frac{u_N(m - \sum_{j \in A} r_j)}{u_N(m)}$. -/
theorem lemma_looperasure {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (hvt : G.IsVertexTransitive) (o : V)
    (hacyc : ¬ G.IsAcyclic) {m L k : ℕ} (hm_even : Even m) (hLg : L < G.girth)
    (hkm : k * (L + 1) < m) (idx : Fin k → ℕ)
    (hdisj : Pairwise fun j₁ j₂ ↦
      Disjoint (cyclicWindow m L (idx j₁)) (cyclicWindow m L (idx j₂))) :
    bridgeExpect G o m (fun w ↦ ∏ j : Fin k, localNoReturnInd L w (idx j)) =
      ∑ A : Finset (Fin k), (-1 : ℝ) ^ A.card *
        ∑ r : A → Finset.Icc 1 L,
          (∏ j : A, treeFirstReturnProb D (r j).1) *
            (returnProb G o (m - ∑ j : A, (r j).1) / returnProb G o m) := by
  classical
  have hm_pos : 0 < m := by omega
  have : Nonempty (WalkOfLength G o o m) := nonempty_walkOfLength_self_even hreg hD o hm_even
  have hum_pos : 0 < returnProb G o m := returnProb_pos_of_even hreg hD o hm_even
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨o⟩)
  have hcard_root : ∀ len : ℕ, (Fintype.card (RootedClosedWalk G len) : ℝ) =
      (Fintype.card V : ℝ) * (D : ℝ) ^ len * returnProb G o len := fun len ↦ by
    rw [card_rootedClosedWalk hreg hD hvt o len, Nat.cast_mul, bridgeCount_def,
      returnProb_eq_walkCount_div hreg hD o len]
    have hDlen : (D : ℝ) ^ len ≠ 0 := by positivity
    field_simp [hDlen]
  let F_iso : RootedClosedWalk G m → ℝ := fun w ↦ ∏ j : Fin k,
    if ∀ r ∈ Finset.Icc 1 L, w.2.val.getVert (idx j % m) ≠ w.2.val.getVert ((idx j + r) % m)
      then (1 : ℝ) else 0
  have hF_bridge : ∀ w : WalkOfLength G o o m,
      F_iso ⟨o, w⟩ = ∏ j : Fin k, localNoReturnInd L w (idx j) := fun w ↦
    Finset.prod_congr rfl fun j _ ↦ by rw [localNoReturnInd_def]
  have hF_inv : ∀ (φ : G ≃g G) (w : RootedClosedWalk G m),
      F_iso ⟨φ w.1, WalkOfLength.mk (w.2.val.map φ.toHom) (by simp)⟩ = F_iso w := fun φ w ↦
    Finset.prod_congr rfl fun j _ ↦ by
      simp [WalkOfLength.val_mk, SimpleGraph.Walk.getVert_map, φ.injective.ne_iff]
  have h_expect_root :
      bridgeExpect G o m (fun w ↦ ∏ j : Fin k, localNoReturnInd L w (idx j)) =
        (∑ w : RootedClosedWalk G m, F_iso w) / (Fintype.card (RootedClosedWalk G m) : ℝ) := by
    rw [← bridgeExpect_eq_rootedClosedWalk hreg hD hvt o m F_iso hF_inv]; simp_rw [hF_bridge]
  have h_ind_expand : ∀ w : RootedClosedWalk G m,
      F_iso w = ∑ A : Finset (Fin k), (-1 : ℝ) ^ A.card *
        ∑ r : A → Finset.Icc 1 L,
          if ∀ j : A, isFirstReturnInWindow w (idx j.1) (r j).1 then (1 : ℝ) else 0 := fun w ↦ by
    let gfun : Fin k → ℝ := fun j ↦
      ∑ r ∈ Finset.Icc 1 L, if isFirstReturnInWindow w (idx j) r then (1 : ℝ) else 0
    have hterm : ∀ j : Fin k,
        (if ∀ r ∈ Finset.Icc 1 L,
            w.2.val.getVert (idx j % m) ≠ w.2.val.getVert ((idx j + r) % m)
          then (1 : ℝ) else 0) = 1 - gfun j := fun j ↦ by
      obtain ⟨v, wv⟩ := w
      have h1 := one_sub_localNoReturnInd_eq_sum (L := L) wv (idx j)
      have h2 : localNoReturnInd L wv (idx j) =
          if ∀ r ∈ Finset.Icc 1 L, wv.val.getVert (idx j % m) ≠ wv.val.getVert ((idx j + r) % m)
            then (1 : ℝ) else 0 := by rw [localNoReturnInd_def]
      rw [← h2]; linarith
    calc
      F_iso w = ∏ j : Fin k, (1 - gfun j) := Finset.prod_congr rfl fun j _ ↦ hterm j
      _ = ∑ A : Finset (Fin k), (-1 : ℝ) ^ A.card * ∏ j : A, gfun j.1 := by
          rw [Finset.prod_sub (fun _ ↦ (1 : ℝ)) gfun Finset.univ, Finset.powerset_univ]
          exact Finset.sum_congr rfl fun A _ ↦ by
            simp only [Finset.prod_const_one, mul_one, Finset.prod_coe_sort]
      _ = ∑ A : Finset (Fin k), (-1 : ℝ) ^ A.card * ∑ r : A → Finset.Icc 1 L,
            ∏ j : A, if isFirstReturnInWindow w (idx j.1) (r j).1 then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun A _ ↦ congrArg _ ?_
          convert Fintype.prod_sum (fun (j : A) (r : Finset.Icc 1 L) ↦
            if isFirstReturnInWindow w (idx j.1) r.1 then (1 : ℝ) else 0) using 2 with j
          exact (Finset.sum_coe_sort (Finset.Icc 1 L)
            (fun r ↦ if isFirstReturnInWindow w (idx j.1) r then (1 : ℝ) else 0)).symm
      _ = _ := Finset.sum_congr rfl fun A _ ↦ congrArg _ (Finset.sum_congr rfl fun r _ ↦ by
          by_cases hall : ∀ j : A, isFirstReturnInWindow w (idx j.1) (r j).1
          · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hall))]
            exact Finset.prod_eq_one fun j _ ↦ ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hall j)))
          · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hall h))]
            push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
            exact Finset.prod_eq_zero (Finset.mem_univ j₀)
              (ite_eq_right_iff.mpr (fun h ↦ False.elim (hj₀ h))))
  obtain ⟨c, hc_lt, hc_out⟩ := exists_root_outside_windows hkm idx
  let a : Fin k → ℕ := fun j ↦ (idx j + (m - c % m)) % m
  have ha_props : ∀ j : Fin k, 1 ≤ a j ∧ a j + L < m ∧
      ∀ t ≤ L, (idx j + t) % m = (c + (a j + t)) % m :=
    fun j ↦ shifted_window_bounds hc_lt (hc_out j)
  have ha_inj : Function.Injective a := fun j₁ j₂ heq ↦ by
    by_contra hne
    have h1_lt : a j₁ < m := by have := (ha_props j₁).2.1; omega
    have h2_lt : a j₂ < m := by have := (ha_props j₂).2.1; omega
    exact Finset.disjoint_left.mp (disjoint_shifted_windows (m := m) (L := L) hc_lt (hdisj hne))
      (mem_cyclicWindow_iff.mpr ⟨0, Nat.zero_le L, by rw [add_zero, Nat.mod_eq_of_lt h1_lt]⟩)
      (mem_cyclicWindow_iff.mpr ⟨0, Nat.zero_le L, by rw [add_zero, heq, Nat.mod_eq_of_lt h2_lt]⟩)
  have hterm_count : ∀ (A : Finset (Fin k)) (r : A → Finset.Icc 1 L),
      (∑ w : RootedClosedWalk G m,
        if ∀ j : A, isFirstReturnInWindow w (idx j.1) (r j).1 then (1 : ℝ) else 0) /
          (Fintype.card (RootedClosedWalk G m) : ℝ) =
        (∏ j : A, treeFirstReturnProb D (r j).1) *
          (returnProb G o (m - ∑ j : A, (r j).1) / returnProb G o m) := fun A r ↦ by
    have hcount_shift :
        (∑ w : RootedClosedWalk G m,
          if ∀ j : A, isFirstReturnInWindow w (idx j.1) (r j).1 then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun w : RootedClosedWalk G m ↦
            ∀ j : A, isFirstReturnInWindow w (a j.1) (r j).1).card : ℝ) := by
      rw [Finset.sum_boole]; congr 1
      refine Finset.card_bij (fun w _ ↦ cyclicShiftWalkEquiv G m c w)
        (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by
          have hrj := Finset.mem_Icc.mp (r j).2
          exact (isFirstReturnInWindow_shift_iff hc_lt (hc_out j.1) hrj.1 hrj.2 w).mp
            ((Finset.mem_filter.mp hw).2 j)⟩)
        (fun _ _ _ _ h ↦ (cyclicShiftWalkEquiv G m c).injective h)
        (fun w' hw' ↦ ⟨(cyclicShiftWalkEquiv G m c).symm w', Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun j ↦ by
            have hrj := Finset.mem_Icc.mp (r j).2
            rw [isFirstReturnInWindow_shift_iff hc_lt (hc_out j.1) hrj.1 hrj.2,
              (cyclicShiftWalkEquiv G m c).apply_symm_apply]
            exact (Finset.mem_filter.mp hw').2 j⟩,
          (cyclicShiftWalkEquiv G m c).apply_symm_apply w'⟩)
    let posSet : Finset ℕ := A.image a
    have hpos_card : posSet.card = A.card := Finset.card_image_of_injective A ha_inj
    let ord : Fin A.card ↪o ℕ := posSet.orderEmbOfFin hpos_card
    let jOf : Fin A.card → A := fun u ↦
      have hex := Finset.mem_image.mp (Finset.orderEmbOfFin_mem posSet hpos_card u)
      ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
    have hjOf_spec : ∀ u : Fin A.card, a (jOf u).1 = ord u := fun u ↦
      (Classical.choose_spec (Finset.mem_image.mp
        (Finset.orderEmbOfFin_mem posSet hpos_card u))).2
    have hjOf_bij : Function.Bijective jOf := by
      refine ⟨fun u₁ u₂ heq ↦ ord.injective ?_, fun j ↦ ?_⟩
      · rw [← hjOf_spec u₁, ← hjOf_spec u₂, congrArg (fun x : A ↦ a x.1) heq]
      · obtain ⟨u, hu⟩ := show a j.1 ∈ Set.range ord by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem a j.2
        exact ⟨u, Subtype.ext (ha_inj (by rw [hjOf_spec u, hu]))⟩
    let segs : List (ℕ × ℕ) := List.ofFn fun u : Fin A.card ↦ (ord u, (r (jOf u)).1)
    have hsegs_mem : ∀ {x : ℕ × ℕ}, x ∈ segs ↔ ∃ u : Fin A.card, (ord u, (r (jOf u)).1) = x :=
      fun {x} ↦ by simp [segs]
    have hsegs_valid : ValidSegs m segs :=
      validSegs_ofFn (m := m) (L := L) A.card (fun u ↦ (ord u, (r (jOf u)).1))
        (fun u ↦ ⟨(Finset.mem_Icc.mp (r (jOf u)).2).1,
          by rw [← hjOf_spec u]; exact (ha_props (jOf u).1).2.1,
          (Finset.mem_Icc.mp (r (jOf u)).2).2⟩)
        (fun u v huv ↦ by
          have hlt_ord : ord u < ord v := ord.strictMono huv
          rw [← hjOf_spec u, ← hjOf_spec v] at hlt_ord ⊢
          have hne : (jOf u).1 ≠ (jOf v).1 := fun h ↦ by
            rw [h] at hlt_ord; exact lt_irrefl _ hlt_ord
          exact disjoint_linear_windows_order (ha_props (jOf u).1).2.1
            (ha_props (jOf v).1).2.1 hlt_ord (disjoint_shifted_windows hc_lt (hdisj hne)))
    have hsegs_leL : ∀ x ∈ segs, x.2 ≤ L := fun x hx ↦ by
      obtain ⟨u, rfl⟩ := hsegs_mem.mp hx; exact (Finset.mem_Icc.mp (r (jOf u)).2).2
    have har_lt : ∀ u : Fin A.card, ord u + (r (jOf u)).1 < m := fun u ↦ by
      have hrj := (Finset.mem_Icc.mp (r (jOf u)).2).2
      have hap := (ha_props (jOf u).1).2.1; rw [← hjOf_spec u]; omega
    have h_equiv_pred :
        (Finset.univ.filter fun w : RootedClosedWalk G m ↦
            ∀ j : A, isFirstReturnInWindow w (a j.1) (r j).1).card =
          (Finset.univ.filter fun w : RootedClosedWalk G m ↦ HasSegsFirstReturn w segs).card := by
      congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hw x hx ↦ ?_, fun hw j ↦ ?_⟩
      · obtain ⟨u, rfl⟩ := hsegs_mem.mp hx
        have hrj := (Finset.mem_Icc.mp (r (jOf u)).2).1
        rw [← isFirstReturnInWindow_linear_iff w hrj (har_lt u), ← hjOf_spec u]; exact hw (jOf u)
      · obtain ⟨u, rfl⟩ := hjOf_bij.2 j
        have hrj := (Finset.mem_Icc.mp (r (jOf u)).2).1
        rw [hjOf_spec u, isFirstReturnInWindow_linear_iff w hrj (har_lt u)]
        exact hw _ (hsegs_mem.mpr ⟨u, rfl⟩)
    have hsum_r : (segs.map Prod.snd).sum = ∑ j : A, (r j).1 := by
      rw [show segs.map Prod.snd = List.ofFn fun u : Fin A.card ↦ (r (jOf u)).1 by
          dsimp only [segs]; rw [List.map_ofFn]; rfl, List.sum_ofFn]
      exact Equiv.sum_comp (Equiv.ofBijective jOf hjOf_bij) (fun j : A ↦ (r j).1)
    have hprod_ft : (segs.map (fun x ↦ treeFirstReturnProb D x.2)).prod =
        ∏ j : A, treeFirstReturnProb D (r j).1 := by
      rw [show segs.map (fun x ↦ treeFirstReturnProb D x.2) =
          List.ofFn fun u : Fin A.card ↦ treeFirstReturnProb D (r (jOf u)).1 by
          dsimp only [segs]; rw [List.map_ofFn]; rfl, List.prod_ofFn]
      exact Equiv.prod_comp (Equiv.ofBijective jOf hjOf_bij)
        (fun j : A ↦ treeFirstReturnProb D (r j).1)
    have hcard_main :=
      card_hasSegsFirstReturn hreg hD hvt o hacyc L hLg segs m hsegs_valid hsegs_leL
    rw [hsum_r, hprod_ft] at hcard_main
    have hsum_le_m : ∑ j : A, (r j).1 ≤ m := by
      have h1 : ∑ j : A, (r j).1 ≤ ∑ _j : A, L :=
        Finset.sum_le_sum fun j _ ↦ (Finset.mem_Icc.mp (r j).2).2
      have h2 : ∑ _j : A, L = A.card * L := by simp
      have h3 : A.card ≤ k := (Finset.card_le_univ A).trans_eq (Finset.card_fin k)
      have h4 : A.card * L ≤ k * (L + 1) := Nat.mul_le_mul h3 (Nat.le_succ L)
      omega
    rw [hcount_shift, h_equiv_pred, hcard_main, hcard_root (m - ∑ j : A, (r j).1), hcard_root m]
    have hpow_m : (D : ℝ) ^ (m - ∑ j : A, (r j).1) * (D : ℝ) ^ (∑ j : A, (r j).1) =
        (D : ℝ) ^ m := by rw [← pow_add, Nat.sub_add_cancel hsum_le_m]
    have hDm_ne : (D : ℝ) ^ m ≠ 0 := by positivity
    have hV_ne : (Fintype.card V : ℝ) ≠ 0 := hV_pos.ne'
    have hum_ne : returnProb G o m ≠ 0 := hum_pos.ne'
    have hnum :
        (Fintype.card V : ℝ) * (D : ℝ) ^ (m - ∑ j : A, (r j).1) *
            returnProb G o (m - ∑ j : A, (r j).1) *
          (((D : ℝ) ^ (∑ j : A, (r j).1)) * ∏ j : A, treeFirstReturnProb D (r j).1) =
        (Fintype.card V : ℝ) * (D : ℝ) ^ m * returnProb G o (m - ∑ j : A, (r j).1) *
          ∏ j : A, treeFirstReturnProb D (r j).1 := by
      calc
        _ = (Fintype.card V : ℝ) *
              ((D : ℝ) ^ (m - ∑ j : A, (r j).1) * (D : ℝ) ^ (∑ j : A, (r j).1)) *
              returnProb G o (m - ∑ j : A, (r j).1) *
              ∏ j : A, treeFirstReturnProb D (r j).1 := by ring
        _ = _ := by rw [hpow_m]
    rw [hnum]; field_simp [hV_ne, hDm_ne, hum_ne]
  rw [h_expect_root]; simp_rw [h_ind_expand]; rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← Finset.mul_sum, mul_div_assoc]; congr 1
  rw [Finset.sum_comm, Finset.sum_div]
  exact Finset.sum_congr rfl fun r _ ↦ hterm_count A r

end LoopDeletion

end Papers.arxiv_2609_35213

