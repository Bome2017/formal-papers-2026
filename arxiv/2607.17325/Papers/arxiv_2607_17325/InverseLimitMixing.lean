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

public import PaperLib.Dynamics.Topological.SubsystemSpace
public import Papers.arxiv_2607_17325.ChainDuality
public import Papers.arxiv_2607_17325.Defs

/-!
# Transitivity and Mixing Between a Set-Valued Map and Its Inverse Limit

Formalization of Section 4 (`\label{sectran}`, Proposition 4.3, Theorem 4.4, and Theorem 4.5)
of Zhao and Wang (`arXiv:2607.17325`), proving unconditionally under standard Lean axioms the
duality between a set-valued map $F : X \to 2^X$ and its inverse set-valued map
$\underleftarrow{F}$, as well as the downward transfer of dynamical properties from the shift
$\sigma$ on the generalized inverse limit $\underleftarrow{\lim}\,F$ to $\underleftarrow{F}$ and
$F$.

## Main declarations

- `setValuedIsTopologicallyTransitive_iff_invSetValued`,
  `setValuedIsWeaklyMixing_iff_invSetValued`, `setValuedIsTopologicallyMixing_iff_invSetValued`:
  unconditional duality of topological transitivity, weak mixing, and topological mixing between
  `F` and `invSetValued F` (`\label{prop1}`(1)–(3); chain duality `(4)–(5)` is provided by
  `Papers.arxiv_2607_17325.ChainDuality`).
- `isWeaklyMixingSeq_of_isTopologicallyWeaklyMixing`: Furstenberg $k$-fold transitivity bridge
  showing that a continuous surjective system with transitive Cartesian square has arbitrarily long
  hitting-time runs.
- `setValuedIsTopologicallyTransitive_of_mahavierShift`,
  `setValuedIsWeaklyMixing_of_mahavierShift`,
  `setValuedIsWeaklyMixing_of_dynamics_isTopologicallyWeaklyMixing`,
  `setValuedIsTopologicallyMixing_of_mahavierShift`: downward transfer of topological
  transitivity, weak mixing, and topological mixing from the shift on `MahavierLimit F` to `F`.
- `invSetValued_isChainTransitive_of_mahavierShift`, `setValuedIsChainTransitive_of_mahavierShift`,
  `invSetValued_isChainMixing_of_isChainMixing`, `invSetValued_isChainMixing_of_mahavierShift`,
  `setValuedIsChainMixing_of_isChainMixing`, `setValuedIsChainMixing_of_mahavierShift`:
  unconditional downward transfer of chain transitivity and chain mixing from the shift on
  `MahavierLimit F` to `invSetValued F` and to `F`.

## Source correspondence

Corresponds to `arxiv.tex`, Section 4:
- Proposition 4.3(1)–(3): `setValuedIsTopologicallyTransitive_iff_invSetValued`,
  `setValuedIsWeaklyMixing_iff_invSetValued`, `setValuedIsTopologicallyMixing_iff_invSetValued`.
- Proposition 4.3(4)–(5): re-exported from
  `Papers.arxiv_2607_17325.ChainDuality`.
- Theorem 4.4: `setValuedIsTopologicallyTransitive_of_mahavierShift`,
  `setValuedIsWeaklyMixing_of_mahavierShift`,
  `setValuedIsWeaklyMixing_of_dynamics_isTopologicallyWeaklyMixing`,
  `setValuedIsTopologicallyMixing_of_mahavierShift`.
- Theorem 4.5: `invSetValued_isChainTransitive_of_mahavierShift`,
  `setValuedIsChainTransitive_of_mahavierShift`, `invSetValued_isChainMixing_of_isChainMixing`,
  `invSetValued_isChainMixing_of_mahavierShift`, `setValuedIsChainMixing_of_isChainMixing`,
  `setValuedIsChainMixing_of_mahavierShift`.
-/

public section

namespace Papers.arxiv_2607_17325

open Filter PaperLib Set Topology

/-! ### Iterate image duality, Furstenberg weak-mixing bridge, and cylinder projections -/

section Helpers

/-- Iterate-image intersection duality between `F` and `invSetValued F`:
`(invSetValued F)^n(U) ∩ V` is nonempty if and only if `F^n(V) ∩ U` is nonempty. -/
private lemma mem_setValuedImageIter_invSetValued_iff {X : Type*} {F : X → Set X} {n : ℕ}
    {U V : Set X} :
    (setValuedImageIter (invSetValued F) n U ∩ V).Nonempty ↔
      (setValuedImageIter F n V ∩ U).Nonempty := by
  simp only [Set.Nonempty, mem_inter_iff, mem_setValuedImageIter_iff,
    mem_setValuedIter_invSetValued_iff]
  constructor
  · rintro ⟨y, ⟨x, hxU, hyx⟩, hyV⟩
    exact ⟨x, ⟨y, hyV, hyx⟩, hxU⟩
  · rintro ⟨x, ⟨y, hyV, hyx⟩, hxU⟩
    exact ⟨y, ⟨x, hxU, hyx⟩, hyV⟩

private lemma prod_iterate_apply_pair {Y : Type*} (f : Y → Y) (n : ℕ) (x y : Y) :
    (Prod.map f f)^[n] (x, y) = (f^[n] x, f^[n] y) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Prod.map_apply, ih]
    rfl

private lemma exists_simultaneous_hit_two {Y : Type*} [TopologicalSpace Y] {f : Y → Y}
    (hwm : Dynamics.IsTopologicallyWeaklyMixing f) {A₁ B₁ A₂ B₂ : Set Y}
    (hA₁ : IsOpen A₁) (hA₁ne : A₁.Nonempty) (hB₁ : IsOpen B₁) (hB₁ne : B₁.Nonempty)
    (hA₂ : IsOpen A₂) (hA₂ne : A₂.Nonempty) (hB₂ : IsOpen B₂) (hB₂ne : B₂.Nonempty) :
    ∃ n : ℕ, (f^[n] '' A₁ ∩ B₁).Nonempty ∧ (f^[n] '' A₂ ∩ B₂).Nonempty := by
  rw [Dynamics.isTopologicallyWeaklyMixing_iff] at hwm
  obtain ⟨n, ⟨⟨y₁, y₂⟩, ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, hxy⟩, hy₁, hy₂⟩⟩ :=
    hwm (A₁ ×ˢ A₂) (B₁ ×ˢ B₂) (hA₁.prod hA₂) (hA₁ne.prod hA₂ne)
      (hB₁.prod hB₂) (hB₁ne.prod hB₂ne)
  rw [prod_iterate_apply_pair, Prod.mk.injEq] at hxy
  exact ⟨n, ⟨y₁, ⟨x₁, hx₁, hxy.1⟩, hy₁⟩, ⟨y₂, ⟨x₂, hx₂, hxy.2⟩, hy₂⟩⟩

private lemma exists_simultaneous_hit_fin {Y : Type*} [TopologicalSpace Y] {f : Y → Y}
    (hf_cont : Continuous f) (hwm : Dynamics.IsTopologicallyWeaklyMixing f) :
    ∀ (k : ℕ) (A B : Fin k → Set Y),
      (∀ j : Fin k, IsOpen (A j)) → (∀ j : Fin k, (A j).Nonempty) →
      (∀ j : Fin k, IsOpen (B j)) → (∀ j : Fin k, (B j).Nonempty) →
      ∃ n : ℕ, ∀ j : Fin k, (f^[n] '' A j ∩ B j).Nonempty
  | 0, _, _, _, _, _, _ => ⟨0, fun j ↦ Fin.elim0 j⟩
  | k + 1, A, B, hAo, hAne, hBo, hBne => by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · obtain ⟨n, hn, _⟩ := exists_simultaneous_hit_two hwm
        (hAo 0) (hAne 0) (hBo 0) (hBne 0) (hAo 0) (hAne 0) (hBo 0) (hBne 0)
      refine ⟨n, fun j ↦ ?_⟩
      obtain rfl : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
      exact hn
    · let j0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
      let jLast : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
      obtain ⟨m, ⟨_, ⟨a0, ha0, hfa0⟩, haLast⟩, ⟨_, ⟨b0, hb0, hfb0⟩, hbLast⟩⟩ :=
        exists_simultaneous_hit_two hwm
          (hAo j0) (hAne j0) (hAo jLast) (hAne jLast)
          (hBo j0) (hBne j0) (hBo jLast) (hBne jLast)
      let U₀ : Set Y := A j0 ∩ (f^[m]) ⁻¹' A jLast
      let V₀ : Set Y := B j0 ∩ (f^[m]) ⁻¹' B jLast
      have hU₀o : IsOpen U₀ := (hAo j0).inter ((hAo jLast).preimage (hf_cont.iterate m))
      have hV₀o : IsOpen V₀ := (hBo j0).inter ((hBo jLast).preimage (hf_cont.iterate m))
      have hU₀ne : U₀.Nonempty := ⟨a0, ha0, by simpa [hfa0] using haLast⟩
      have hV₀ne : V₀.Nonempty := ⟨b0, hb0, by simpa [hfb0] using hbLast⟩
      let A' : Fin k → Set Y := fun j ↦
        if j.1 = 0 then U₀ else A ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩
      let B' : Fin k → Set Y := fun j ↦
        if j.1 = 0 then V₀ else B ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩
      have hA'o : ∀ j : Fin k, IsOpen (A' j) := fun j ↦ by
        dsimp only [A']
        split_ifs
        · exact hU₀o
        · exact hAo _
      have hA'ne : ∀ j : Fin k, (A' j).Nonempty := fun j ↦ by
        dsimp only [A']
        split_ifs
        · exact hU₀ne
        · exact hAne _
      have hB'o : ∀ j : Fin k, IsOpen (B' j) := fun j ↦ by
        dsimp only [B']
        split_ifs
        · exact hV₀o
        · exact hBo _
      have hB'ne : ∀ j : Fin k, (B' j).Nonempty := fun j ↦ by
        dsimp only [B']
        split_ifs
        · exact hV₀ne
        · exact hBne _
      obtain ⟨n, hn⟩ := exists_simultaneous_hit_fin hf_cont hwm k A' B' hA'o hA'ne hB'o hB'ne
      refine ⟨n, fun j ↦ ?_⟩
      by_cases hj0 : j.1 = 0
      · have hj_eq : j = j0 := Fin.ext hj0
        rw [hj_eq]
        obtain ⟨_, ⟨x, hxU, rfl⟩, hxV⟩ := hn ⟨0, hk_pos⟩
        simp only [A', B', ↓reduceIte] at hxU hxV
        exact ⟨f^[n] x, ⟨x, hxU.1, rfl⟩, hxV.1⟩
      · by_cases hjk : j.1 < k
        · have hj_eq : (⟨j.1, Nat.lt_succ_of_lt hjk⟩ : Fin (k + 1)) = j := Fin.ext rfl
          simpa only [A', B', ite_eq_right_iff.mpr fun h ↦ False.elim (hj0 h), hj_eq] using
            hn ⟨j.1, hjk⟩
        · have hjeq : j = jLast := by
            have hjk_le : k ≤ j.1 := not_lt.mp hjk
            have hj_lt : j.1 < k + 1 := j.isLt
            exact Fin.ext (by dsimp [jLast]; omega)
          rw [hjeq]
          obtain ⟨_, ⟨x, hxU, rfl⟩, hxV⟩ := hn ⟨0, hk_pos⟩
          simp only [A', B', ↓reduceIte] at hxU hxV
          have hyA : f^[m] x ∈ A jLast := hxU.2
          have hyB : f^[n] (f^[m] x) ∈ B jLast := by
            have hcomm : f^[n] (f^[m] x) = f^[m] (f^[n] x) := by
              rw [← Function.iterate_add_apply, Nat.add_comm n m, Function.iterate_add_apply]
            rw [hcomm]
            exact hxV.2
          exact ⟨f^[n] (f^[m] x), ⟨f^[m] x, hyA, rfl⟩, hyB⟩

private lemma exists_run_ge_of_isTopologicallyWeaklyMixing {Y : Type*} [TopologicalSpace Y]
    {f : Y → Y} (hf_cont : Continuous f) (hf_surj : Function.Surjective f)
    (hwm : Dynamics.IsTopologicallyWeaklyMixing f) {U V : Set Y}
    (hU : IsOpen U) (hUne : U.Nonempty) (hV : IsOpen V) (hVne : V.Nonempty) (M i : ℕ) :
    ∃ n ≥ M, ∀ j ≤ i, (f^[n + j] '' U ∩ V).Nonempty := by
  let A : Fin (i + 1) → Set Y := fun _ ↦ U
  let B : Fin (i + 1) → Set Y := fun j ↦ (f^[M + j.1]) ⁻¹' V
  have hAo : ∀ j : Fin (i + 1), IsOpen (A j) := fun _ ↦ hU
  have hAne : ∀ j : Fin (i + 1), (A j).Nonempty := fun _ ↦ hUne
  have hBo : ∀ j : Fin (i + 1), IsOpen (B j) := fun j ↦
    hV.preimage (hf_cont.iterate (M + j.1))
  have hBne : ∀ j : Fin (i + 1), (B j).Nonempty := fun j ↦ by
    obtain ⟨v, hv⟩ := hVne
    obtain ⟨x, hx⟩ := (hf_surj.iterate (M + j.1)) v
    exact ⟨x, by simpa [B, hx] using hv⟩
  obtain ⟨n₀, hn₀⟩ := exists_simultaneous_hit_fin hf_cont hwm (i + 1) A B hAo hAne hBo hBne
  refine ⟨M + n₀, Nat.le_add_right M n₀, fun j hj ↦ ?_⟩
  obtain ⟨_, ⟨u, huU, rfl⟩, huB⟩ := hn₀ ⟨j, Nat.lt_succ_of_le hj⟩
  have heq : f^[M + j] (f^[n₀] u) = f^[M + n₀ + j] u := by
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  exact ⟨f^[M + n₀ + j] u, ⟨u, huU, rfl⟩, heq ▸ huB⟩

/-- Furstenberg weak-mixing bridge: if a continuous surjective map `f : Y → Y` is topologically
weakly mixing (`Dynamics.IsTopologicallyWeaklyMixing f`), then for any nonempty open sets `U, V`
the hitting-time set `{n | (f^[n] '' U ∩ V).Nonempty}` contains arbitrarily long runs. -/
theorem isWeaklyMixingSeq_of_isTopologicallyWeaklyMixing {Y : Type*} [TopologicalSpace Y]
    {f : Y → Y} (hf_cont : Continuous f) (hf_surj : Function.Surjective f)
    (hwm : Dynamics.IsTopologicallyWeaklyMixing f) :
    IsWeaklyMixingSeq f := by
  intro U V hU hUne hV hVne
  have hex : ∀ M i : ℕ, ∃ n ≥ M, ∀ j ≤ i, (f^[n + j] '' U ∩ V).Nonempty :=
    exists_run_ge_of_isTopologicallyWeaklyMixing hf_cont hf_surj hwm hU hUne hV hVne
  let next : ℕ → ℕ → ℕ := fun i prev ↦ Classical.choose (hex (prev + 1) i)
  let s : ℕ → ℕ := Nat.rec (Classical.choose (hex 1 0)) (fun i prev ↦ next (i + 1) prev)
  have hs_succ : ∀ i : ℕ, s i < s (i + 1) := fun i ↦ by
    have hge : s i + 1 ≤ next (i + 1) (s i) :=
      (Classical.choose_spec (hex (s i + 1) (i + 1))).1
    exact lt_of_lt_of_le (Nat.lt_succ_self (s i)) hge
  refine ⟨s, strictMono_nat_of_lt_succ hs_succ, fun i hi j hj ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 1 := ⟨i - 1, by omega⟩
  have hspec := (Classical.choose_spec (hex (s k + 1) (k + 1))).2
  exact hspec j hj

/-- A finite orbit segment of `mahavierShift` witnessing intersection of cylinder sets in
`MahavierLimit F` yields a point in `setValuedImageIter F n U ∩ V`. -/
private lemma exists_mem_setValuedImageIter_of_mahavierShift {X : Type*} {F : X → Set X}
    {U V : Set X} {n : ℕ}
    (h : ((mahavierShift (F := F))^[n] '' {x : MahavierLimit F | x.seq 0 ∈ V} ∩
      {x : MahavierLimit F | x.seq 0 ∈ U}).Nonempty) :
    (setValuedImageIter F n U ∩ V).Nonempty := by
  obtain ⟨y, ⟨x, hxV, rfl⟩, hyU⟩ := h
  change x.seq 0 ∈ V at hxV
  change ((mahavierShift (F := F))^[n] x).seq 0 ∈ U at hyU
  rw [mahavierShift_iterate_seq, zero_add] at hyU
  have hmem : x.seq 0 ∈ setValuedIter F n (x.seq n) := by
    rw [mem_setValuedIter_iff_exists_chain]
    refine ⟨fun j ↦ x.seq (n - j), by simp, by simp, fun j hj ↦ ?_⟩
    have hidx : n - (j + 1) + 1 = n - j := by omega
    simpa only [hidx] using x.mem (n - (j + 1))
  exact ⟨x.seq 0, mem_setValuedImageIter_iff.mpr ⟨x.seq n, hyU, hmem⟩, hxV⟩

/-- Projecting a finite `ε`-chain of `mahavierShift` on `MahavierLimit F` onto coordinate `0`
produces a `δ`-chain of `invSetValued F` on `X` whenever `ε < δ`. -/
private lemma proj_zero_isSetValuedDeltaChain_invSetValued {X : Type*} [MetricSpace X]
    [CompactSpace X] {F : X → Set X} {ε δ : ℝ} (hε : ε < δ) {n : ℕ} {z : ℕ → MahavierLimit F}
    (hz : Dynamics.IsFiniteDeltaChain (mahavierShift (F := F)) ε n z) :
    IsSetValuedDeltaChain (invSetValued F) δ n (fun i ↦ (z i).seq 0) := by
  intro i hi
  have hstep : dist (mahavierShift (z i)) (z (i + 1)) ≤ ε :=
    (Dynamics.isFiniteDeltaChain_iff.mp hz) i hi
  have hmem : (z i).seq 1 ∈ invSetValued F ((z i).seq 0) := (z i).mem 0
  calc Metric.infDist ((z (i + 1)).seq 0) (invSetValued F ((z i).seq 0))
      ≤ dist ((z (i + 1)).seq 0) ((z i).seq 1) := Metric.infDist_le_dist_of_mem hmem
    _ = dist ((mahavierShift (z i)).seq 0) ((z (i + 1)).seq 0) := dist_comm _ _
    _ ≤ dist (mahavierShift (z i)) (z (i + 1)) := dist_seq_zero_le_dist _ _
    _ ≤ ε := hstep
    _ < δ := hε

end Helpers

/-! ### Duality between `F` and `\underleftarrow{F}` for transitivity and mixing -/

section InverseMapDuality

/-- A set-valued map `F : X → Set X` is topologically transitive if and only if
`invSetValued F` is topologically transitive. -/
theorem setValuedIsTopologicallyTransitive_iff_invSetValued {X : Type*} [TopologicalSpace X]
    (F : X → Set X) :
    SetValuedIsTopologicallyTransitive F ↔ SetValuedIsTopologicallyTransitive (invSetValued F) := by
  constructor
  · intro hF U V hU hUne hV hVne
    obtain ⟨n, hn⟩ := hF V U hV hVne hU hUne
    exact ⟨n, mem_setValuedImageIter_invSetValued_iff.mpr hn⟩
  · intro hInv U V hU hUne hV hVne
    obtain ⟨n, hn⟩ := hInv V U hV hVne hU hUne
    exact ⟨n, mem_setValuedImageIter_invSetValued_iff.mp hn⟩

/-- A set-valued map `F : X → Set X` is weakly mixing if and only if `invSetValued F` is weakly
mixing. -/
theorem setValuedIsWeaklyMixing_iff_invSetValued {X : Type*} [TopologicalSpace X]
    (F : X → Set X) :
    SetValuedIsWeaklyMixing F ↔ SetValuedIsWeaklyMixing (invSetValued F) := by
  constructor
  · intro hF U V hU hUne hV hVne
    obtain ⟨s, hs, hrun⟩ := hF V U hV hVne hU hUne
    exact ⟨s, hs, fun i hi j hj ↦ mem_setValuedImageIter_invSetValued_iff.mpr (hrun i hi j hj)⟩
  · intro hInv U V hU hUne hV hVne
    obtain ⟨s, hs, hrun⟩ := hInv V U hV hVne hU hUne
    exact ⟨s, hs, fun i hi j hj ↦ mem_setValuedImageIter_invSetValued_iff.mp (hrun i hi j hj)⟩

/-- A set-valued map `F : X → Set X` is topologically mixing if and only if `invSetValued F` is
topologically mixing. -/
theorem setValuedIsTopologicallyMixing_iff_invSetValued {X : Type*} [TopologicalSpace X]
    (F : X → Set X) :
    SetValuedIsTopologicallyMixing F ↔ SetValuedIsTopologicallyMixing (invSetValued F) := by
  constructor
  · intro hF U V hU hUne hV hVne
    obtain ⟨M, hM⟩ := hF V U hV hVne hU hUne
    exact ⟨M, fun n hn ↦ mem_setValuedImageIter_invSetValued_iff.mpr (hM n hn)⟩
  · intro hInv U V hU hUne hV hVne
    obtain ⟨M, hM⟩ := hInv V U hV hVne hU hUne
    exact ⟨M, fun n hn ↦ mem_setValuedImageIter_invSetValued_iff.mp (hM n hn)⟩

end InverseMapDuality

/-! ### Transitivity and mixing from `\underleftarrow{\lim} F` to `F` -/

section InverseLimitToMap

/-- Openness and nonemptiness of swapped coordinate-`0` cylinder sets in `MahavierLimit F`. -/
private lemma exists_mahavierLimit_cylinder_pair {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : X → Set X} (hsurj : ∀ x : X, ∃ y : X, x ∈ F y) {U V : Set X}
    (hU : IsOpen U) (hUne : U.Nonempty) (hV : IsOpen V) (hVne : V.Nonempty) :
    IsOpen {x : MahavierLimit F | x.seq 0 ∈ V} ∧
      {x : MahavierLimit F | x.seq 0 ∈ V}.Nonempty ∧
      IsOpen {x : MahavierLimit F | x.seq 0 ∈ U} ∧
      {x : MahavierLimit F | x.seq 0 ∈ U}.Nonempty := by
  obtain ⟨u₀, hu₀⟩ := hUne
  obtain ⟨v₀, hv₀⟩ := hVne
  obtain ⟨xu, hxu⟩ := exists_mahavierLimit_seq_zero hsurj u₀
  obtain ⟨xv, hxv⟩ := exists_mahavierLimit_seq_zero hsurj v₀
  exact ⟨isOpen_mahavierLimit_seq_zero hV, ⟨xv, by simpa [hxv] using hv₀⟩,
    isOpen_mahavierLimit_seq_zero hU, ⟨xu, by simpa [hxu] using hu₀⟩⟩

/-- If `F` is surjective on a compact metric space `X` and the shift on `MahavierLimit F` is
topologically transitive, then `F` is topologically transitive. -/
theorem setValuedIsTopologicallyTransitive_of_mahavierShift
    {X : Type*} [MetricSpace X] [CompactSpace X] {F : X → Set X}
    (hsurj : ∀ x : X, ∃ y : X, x ∈ F y)
    (htrans : Dynamics.IsTopologicallyTransitive (mahavierShift (F := F))) :
    SetValuedIsTopologicallyTransitive F := by
  intro U V hU hUne hV hVne
  obtain ⟨h𝒰, h𝒰ne, h𝒱, h𝒱ne⟩ := exists_mahavierLimit_cylinder_pair hsurj hU hUne hV hVne
  obtain ⟨n, hn⟩ := htrans _ _ h𝒰 h𝒰ne h𝒱 h𝒱ne
  exact ⟨n, exists_mem_setValuedImageIter_of_mahavierShift hn⟩

/-- If `F` is surjective on a compact metric space `X` and the shift on `MahavierLimit F` is
weakly mixing via arbitrarily long runs, then `F` is weakly mixing. -/
theorem setValuedIsWeaklyMixing_of_mahavierShift
    {X : Type*} [MetricSpace X] [CompactSpace X] {F : X → Set X}
    (hsurj : ∀ x : X, ∃ y : X, x ∈ F y)
    (hwm : IsWeaklyMixingSeq (mahavierShift (F := F))) :
    SetValuedIsWeaklyMixing F := by
  intro U V hU hUne hV hVne
  obtain ⟨h𝒰, h𝒰ne, h𝒱, h𝒱ne⟩ := exists_mahavierLimit_cylinder_pair hsurj hU hUne hV hVne
  obtain ⟨s, hs, hrun⟩ := hwm _ _ h𝒰 h𝒰ne h𝒱 h𝒱ne
  exact ⟨s, hs, fun i hi j hj ↦ exists_mem_setValuedImageIter_of_mahavierShift (hrun i hi j hj)⟩

/-- If `F` is surjective with nonempty values on a compact metric space `X` and the shift on
`MahavierLimit F` is topologically weakly mixing (`Dynamics.IsTopologicallyWeaklyMixing`), then
`F` is weakly mixing. -/
theorem setValuedIsWeaklyMixing_of_dynamics_isTopologicallyWeaklyMixing
    {X : Type*} [MetricSpace X] [CompactSpace X] {F : X → Set X}
    (hne : ∀ x : X, (F x).Nonempty) (hsurj : ∀ x : X, ∃ y : X, x ∈ F y)
    (hwm : Dynamics.IsTopologicallyWeaklyMixing (mahavierShift (F := F))) :
    SetValuedIsWeaklyMixing F :=
  setValuedIsWeaklyMixing_of_mahavierShift hsurj
    (isWeaklyMixingSeq_of_isTopologicallyWeaklyMixing continuous_mahavierShift
      (surjective_mahavierShift hne) hwm)

/-- If `F` is surjective on a compact metric space `X` and the shift on `MahavierLimit F` is
topologically mixing, then `F` is topologically mixing. -/
theorem setValuedIsTopologicallyMixing_of_mahavierShift
    {X : Type*} [MetricSpace X] [CompactSpace X] {F : X → Set X}
    (hsurj : ∀ x : X, ∃ y : X, x ∈ F y)
    (hmix : Dynamics.IsTopologicallyMixing (mahavierShift (F := F))) :
    SetValuedIsTopologicallyMixing F := by
  intro U V hU hUne hV hVne
  obtain ⟨h𝒰, h𝒰ne, h𝒱, h𝒱ne⟩ := exists_mahavierLimit_cylinder_pair hsurj hU hUne hV hVne
  obtain ⟨M, hM⟩ := hmix _ _ h𝒰 h𝒰ne h𝒱 h𝒱ne
  exact ⟨M, fun n hn ↦ exists_mem_setValuedImageIter_of_mahavierShift (hM n hn)⟩

end InverseLimitToMap

/-! ### Chain transitivity and chain mixing from `\underleftarrow{\lim} F` to `F` -/

section InverseLimitChainProperties

/-- If `F` is surjective on a compact metric space `X` and the shift on `MahavierLimit F` is
chain transitive, then `invSetValued F` is chain transitive. -/
theorem invSetValued_isChainTransitive_of_mahavierShift
    {X : Type*} [MetricSpace X] [CompactSpace X] {F : X → Set X}
    (hsurj : ∀ x : X, ∃ y : X, x ∈ F y)
    (hchain : IsChainTransitive (mahavierShift (F := F))) :
    SetValuedIsChainTransitive (invSetValued F) := by
  intro x₀ y₀ δ hδ
  obtain ⟨x, hx⟩ := exists_mahavierLimit_seq_zero hsurj x₀
  obtain ⟨y, hy⟩ := exists_mahavierLimit_seq_zero hsurj y₀
  obtain ⟨k, hk, z, hz0, hzk, hz_chain⟩ := hchain x y (δ / 2) (half_pos hδ)
  refine ⟨k, hk, fun i ↦ (z i).seq 0, by simp [hz0, hx], by simp [hzk, hy], ?_⟩
  have hfin : Dynamics.IsFiniteDeltaChain (mahavierShift (F := F)) (δ / 2) k z :=
    Dynamics.isFiniteDeltaChain_iff.mpr fun i hi ↦ (hz_chain i hi).le
  exact proj_zero_isSetValuedDeltaChain_invSetValued (half_lt_self hδ) hfin

/-- If `F : X → 2^X` is surjective and upper hemicontinuous on a compact metric space `X` and the
shift on `MahavierLimit F` is chain transitive, then `F` is unconditionally chain transitive. -/
theorem setValuedIsChainTransitive_of_mahavierShift
    {X : Type*} [MetricSpace X] [CompactSpace X] {F : X → Set X}
    (hFcl : IsNonemptyClosedValued F) (hF : UpperHemicontinuous F)
    (hsurj : ∀ x : X, ∃ y : X, x ∈ F y)
    (hchain : IsChainTransitive (mahavierShift (F := F))) :
    SetValuedIsChainTransitive F :=
  (setValuedIsChainTransitive_iff_invSetValued hFcl hF hsurj).mpr
    (invSetValued_isChainTransitive_of_mahavierShift hsurj hchain)

/-- If `F` is surjective on a compact metric space `X` and the shift on `MahavierLimit F`
satisfies pointwise strict-step chain mixing, then `invSetValued F` is chain mixing. -/
theorem invSetValued_isChainMixing_of_isChainMixing
    {X : Type*} [MetricSpace X] [CompactSpace X] {F : X → Set X}
    (hsurj : ∀ x : X, ∃ y : X, x ∈ F y)
    (hmix : IsChainMixing (mahavierShift (F := F))) :
    SetValuedIsChainMixing (invSetValued F) := by
  intro x₀ y₀ δ hδ
  obtain ⟨x, hx⟩ := exists_mahavierLimit_seq_zero hsurj x₀
  obtain ⟨y, hy⟩ := exists_mahavierLimit_seq_zero hsurj y₀
  obtain ⟨N, hN⟩ := hmix x y (δ / 2) (half_pos hδ)
  refine ⟨N, fun n hn hn1 ↦ ?_⟩
  obtain ⟨z, hz0, hzn, hz_chain⟩ := hN n hn hn1
  refine ⟨fun i ↦ (z i).seq 0, by simp [hz0, hx], by simp [hzn, hy], ?_⟩
  have hfin : Dynamics.IsFiniteDeltaChain (mahavierShift (F := F)) (δ / 2) n z :=
    Dynamics.isFiniteDeltaChain_iff.mpr fun i hi ↦ (hz_chain i hi).le
  exact proj_zero_isSetValuedDeltaChain_invSetValued (half_lt_self hδ) hfin

/-- If `F` is surjective on a compact metric space `X` and the shift on `MahavierLimit F`
satisfies uniform chain mixing (`Dynamics.IsChainMixing`), then `invSetValued F` is chain
mixing. -/
theorem invSetValued_isChainMixing_of_mahavierShift
    {X : Type*} [MetricSpace X] [CompactSpace X] {F : X → Set X}
    (hsurj : ∀ x : X, ∃ y : X, x ∈ F y)
    (hmix : Dynamics.IsChainMixing (mahavierShift (F := F))) :
    SetValuedIsChainMixing (invSetValued F) :=
  invSetValued_isChainMixing_of_isChainMixing hsurj (isChainMixing_of_dynamics_isChainMixing hmix)

/-- If `F : X → 2^X` is surjective and upper hemicontinuous on a compact metric space `X` and the
shift on `MahavierLimit F` satisfies pointwise strict-step chain mixing, then `F` is
unconditionally chain mixing. -/
theorem setValuedIsChainMixing_of_isChainMixing
    {X : Type*} [MetricSpace X] [CompactSpace X] {F : X → Set X}
    (hFcl : IsNonemptyClosedValued F) (hF : UpperHemicontinuous F)
    (hsurj : ∀ x : X, ∃ y : X, x ∈ F y)
    (hmix : IsChainMixing (mahavierShift (F := F))) :
    SetValuedIsChainMixing F :=
  (setValuedIsChainMixing_iff_invSetValued hFcl hF hsurj).mpr
    (invSetValued_isChainMixing_of_isChainMixing hsurj hmix)

/-- If `F : X → 2^X` is surjective and upper hemicontinuous on a compact metric space `X` and the
shift on `MahavierLimit F` satisfies uniform chain mixing (`Dynamics.IsChainMixing`), then `F` is
unconditionally chain mixing. -/
theorem setValuedIsChainMixing_of_mahavierShift
    {X : Type*} [MetricSpace X] [CompactSpace X] {F : X → Set X}
    (hFcl : IsNonemptyClosedValued F) (hF : UpperHemicontinuous F)
    (hsurj : ∀ x : X, ∃ y : X, x ∈ F y)
    (hmix : Dynamics.IsChainMixing (mahavierShift (F := F))) :
    SetValuedIsChainMixing F :=
  setValuedIsChainMixing_of_isChainMixing hFcl hF hsurj
    (isChainMixing_of_dynamics_isChainMixing hmix)

end InverseLimitChainProperties

end Papers.arxiv_2607_17325
