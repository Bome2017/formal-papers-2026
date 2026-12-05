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

import Mathlib.Tactic.TFAE

/-!
# Shadowing of a Set-Valued Map and Its Generalized Inverse Limit

Formalization of Section 3 of Zhao and Wang (`arXiv:2607.17325`), establishing
the equivalence of the shadowing property across a surjective upper hemicontinuous set-valued
map $F : X \to 2^X$, its inverse set-valued map $\underleftarrow{F}$, and the shift maps $\sigma$
on the generalized inverse limits $\underleftarrow{\lim}\,\underleftarrow{F}$ and
$\underleftarrow{\lim}\,F$ over a compact metric space $X$, proved under standard Lean axioms.

## Main declarations

- `exists_delta_chain_shadowed_of_upperHemicontinuous`: finite $\delta$-chains of a nonempty
  closed-valued upper hemicontinuous map on a compact metric space are $\varepsilon$-shadowed by
  finite orbits (repaired finite-chain shadowing lemma).
- `setValuedHasShadowing_of_mahavierShift_inv`: if $\mathrm{diam}(X) \le 1$, $F$ is nonempty
  closed-valued and upper hemicontinuous, and the shift on
  $\underleftarrow{\lim}\,\underleftarrow{F}$ has shadowing, then $F$ has shadowing.
- `mahavierShift_inv_hasShadowing`: if $\mathrm{diam}(X) \le 1$ and $F$ has shadowing, then the
  shift on $\underleftarrow{\lim}\,\underleftarrow{F}$ has shadowing.
- `setValuedHasShadowing_iff_mahavierShift_inv`: $F$ has shadowing if and only if the shift on
  $\underleftarrow{\lim}\,\underleftarrow{F}$ has shadowing.
- `invSetValued_hasShadowing_iff_mahavierShift`: $\underleftarrow{F}$ has shadowing if and only if
  the shift on $\underleftarrow{\lim}\,F$ has shadowing.
- `setValuedHasShadowing_iff_invSetValued`: on any compact metric space (without diameter,
  continuity, or openness assumptions), a surjective upper hemicontinuous set-valued map $F$ has
  shadowing if and only if $\underleftarrow{F}$ has shadowing.
- `shadowing_tfae`: `List.TFAE` equivalence of shadowing for $F$, $\underleftarrow{F}$, the shift
  on $\underleftarrow{\lim}\,\underleftarrow{F}$, and the shift on $\underleftarrow{\lim}\,F$.

## Source correspondence

Corresponds to `arxiv.tex`, Section 3:
- `\label{forth41}`: `exists_delta_chain_shadowed_of_upperHemicontinuous` (with the erroneous fixed
  initial point $z_0 = x_0$ dropped so the statement holds for all upper hemicontinuous maps).
- `\label{thm2}`: `setValuedHasShadowing_of_mahavierShift_inv`.
- `\label{thm3}`: `mahavierShift_inv_hasShadowing`.
- `\label{cor1}`: `setValuedHasShadowing_iff_mahavierShift_inv`.
- `\label{cor2}`: `invSetValued_hasShadowing_iff_mahavierShift`.
- `\label{thm:equiv}`: `setValuedHasShadowing_iff_invSetValued`.
- `\label{cor:all}`: `shadowing_tfae`.
-/

@[expose] public section

namespace Papers.arxiv_2607_17325

open Filter PaperLib Set Topology

/-! ### Orbit extension, finite-chain shadowing, and diagonal estimates -/

section Helpers

/-- Extend a finite sequence `(u 0, ..., u M)` inductively past `M` using a selector `g`. -/
private def extendOrbit {X : Type*} (g : X → X) (M : ℕ) (u : ℕ → X) : ℕ → X
  | 0 => u 0
  | j + 1 => if j < M then u (j + 1) else g (extendOrbit g M u j)

private lemma extendOrbit_eq_of_le {X : Type*} (g : X → X) (M : ℕ) (u : ℕ → X) {j : ℕ}
    (hj : j ≤ M) : extendOrbit g M u j = u j := by
  induction j with
  | zero => rfl
  | succ j _ =>
    simp only [extendOrbit]
    exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (Nat.lt_of_succ_le hj))

private lemma extendOrbit_isSetValuedOrbit {X : Type*} {F : X → Set X} {g : X → X}
    (hg : ∀ x : X, g x ∈ F x) {M : ℕ} {u : ℕ → X} (hu : IsSetValuedFiniteOrbit F M u) :
    IsSetValuedOrbit F (extendOrbit g M u) := by
  intro j
  simp only [extendOrbit]
  split_ifs with hj
  · rw [extendOrbit_eq_of_le g M u (Nat.le_of_lt hj)]
    exact hu j hj
  · exact hg (extendOrbit g M u j)

/-- Every finite `δ`-chain of a map with shadowing is `ε`-shadowed by a finite orbit. -/
private lemma exists_finiteOrbit_shadowing_deltaChain {X : Type*} [PseudoMetricSpace X]
    {F : X → Set X} (hFcl : IsNonemptyClosedValued F) (hshad : SetValuedHasShadowing F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (M : ℕ) (w : ℕ → X), IsSetValuedDeltaChain F δ M w →
      ∃ u : ℕ → X, IsSetValuedFiniteOrbit F M u ∧ ∀ j ≤ M, dist (u j) (w j) < ε := by
  obtain ⟨δ, hδ, hsh⟩ := hshad ε hε
  refine ⟨δ, hδ, fun M w hw ↦ ?_⟩
  choose g hg using fun x ↦ (hFcl x).1
  let wExt : ℕ → X := extendOrbit g M w
  have hwExt : IsSetValuedDeltaPseudoOrbit F δ wExt := by
    intro j
    by_cases hj : j < M
    · have hj0 : wExt j = w j := extendOrbit_eq_of_le g M w (Nat.le_of_lt hj)
      have hj1 : wExt (j + 1) = w (j + 1) := extendOrbit_eq_of_le g M w (Nat.succ_le_of_lt hj)
      rw [hj0, hj1]
      exact hw j hj
    · have hmem : wExt (j + 1) ∈ F (wExt j) := by
        simp only [wExt, extendOrbit, ite_eq_right_iff.mpr fun h ↦ False.elim (hj h)]
        exact hg (extendOrbit g M w j)
      rw [Metric.infDist_zero_of_mem hmem]
      exact hδ
  obtain ⟨u, hu_orb, hu_dist⟩ := hsh wExt hwExt
  refine ⟨u, fun j _ ↦ hu_orb j, fun j hj ↦ ?_⟩
  simpa only [wExt, extendOrbit_eq_of_le g M w hj] using hu_dist j

/-- Diagonal distance estimate along a `δ`-pseudo-orbit of the shift on
`MahavierLimit (invSetValued F)`. -/
private lemma diagonal_dist_bound {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : X → Set X} {δ : ℝ} {x : ℕ → MahavierLimit (invSetValued F)}
    (hx : Dynamics.IsDeltaPseudoOrbit (mahavierShift (F := invSetValued F)) δ x) :
    ∀ j i : ℕ, dist ((x i).seq j) ((x (i + j)).seq 0) ≤ δ * ((j : ℝ) * ((j : ℝ) + 1) / 2) := by
  intro j
  induction j with
  | zero =>
    intro i
    simp
  | succ j ih =>
    intro i
    have hstep : dist ((x i).seq (j + 1)) ((x (i + 1)).seq j) ≤ ((j : ℝ) + 1) * δ := by
      have hdiv : dist ((mahavierShift (F := invSetValued F) (x i)).seq j) ((x (i + 1)).seq j) /
          ((j : ℝ) + 1) < δ :=
        lt_of_le_of_lt (dist_seq_div_le_dist _ _ j) ((Dynamics.isDeltaPseudoOrbit_iff.mp hx) i)
      rw [mahavierShift_seq] at hdiv
      exact ((div_lt_iff₀ (by positivity)).mp hdiv).le.trans_eq (mul_comm _ _)
    calc dist ((x i).seq (j + 1)) ((x (i + (j + 1))).seq 0)
        ≤ dist ((x i).seq (j + 1)) ((x (i + 1)).seq j) +
            dist ((x (i + 1)).seq j) ((x ((i + 1) + j)).seq 0) := by
          rw [show i + (j + 1) = (i + 1) + j by omega]
          exact dist_triangle _ _ _
      _ ≤ ((j : ℝ) + 1) * δ + δ * ((j : ℝ) * ((j : ℝ) + 1) / 2) :=
          add_le_add hstep (ih (i + 1))
      _ = δ * (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1) / 2) := by
          push_cast
          ring

end Helpers

/-! ### Finite-chain shadowing for upper hemicontinuous maps -/

section FiniteChainShadowing

/-- On a compact metric space, for any nonempty closed-valued upper hemicontinuous set-valued map
`F`, every `ε > 0`, and every `k : ℕ`, there exists `δ > 0` such that any finite `δ`-chain
`(x_0, ..., x_k)` of `F` is `ε`-shadowed by a finite orbit `(z_0, ..., z_k)` of `F`. -/
theorem exists_delta_chain_shadowed_of_upperHemicontinuous {X : Type*} [MetricSpace X]
    [CompactSpace X] {F : X → Set X} (hFcl : IsNonemptyClosedValued F)
    (hF : UpperHemicontinuous F) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ δ > 0, ∀ x : ℕ → X, IsSetValuedDeltaChain F δ k x →
      ∃ z : ℕ → X, IsSetValuedFiniteOrbit F k z ∧ ∀ i ≤ k, dist (z i) (x i) < ε := by
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ x : ℕ → X, IsSetValuedDeltaChain F (1 / ((n : ℝ) + 1)) k x ∧
      ∀ z : ℕ → X, IsSetValuedFiniteOrbit F k z → ∃ i ≤ k, ε ≤ dist (z i) (x i) := fun n ↦
    hnot (1 / ((n : ℝ) + 1)) (by positivity)
  choose x hx_chain hx_no using hex
  let u : ℕ → (Fin (k + 1) → X) := fun n j ↦ x n j
  obtain ⟨zFin, _, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.tendsto_subseq (fun n ↦ Set.mem_univ (u n))
  let z : ℕ → X := fun i ↦
    if hi : i ≤ k then zFin ⟨i, Nat.lt_succ_of_le hi⟩ else zFin ⟨k, Nat.lt_succ_self k⟩
  have hz_tendsto : ∀ i ≤ k, Tendsto (fun m : ℕ ↦ x (φ m) i) atTop (𝓝 (z i)) := by
    intro i hi
    have hpi := (tendsto_pi_nhds.mp hφ_lim) ⟨i, Nat.lt_succ_of_le hi⟩
    simpa only [z, dite_eq_left hi, u, Function.comp_apply] using hpi
  have hG : HasClosedGraph F :=
    hasClosedGraph_of_upperHemicontinuous hF (fun a ↦ (hFcl a).2)
  have hz_orb : IsSetValuedFiniteOrbit F k z := by
    intro i hi
    have h_step : ∀ m : ℕ, ∃ w ∈ F (x (φ m) i),
        dist (x (φ m) (i + 1)) w < 1 / ((φ m : ℝ) + 1) := by
      intro m
      exact (Metric.infDist_lt_iff (hFcl (x (φ m) i)).1).mp (hx_chain (φ m) i hi)
    choose w hw_mem hw_dist using h_step
    have hinv_lim : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((φ m : ℝ) + 1)) atTop (𝓝 0) := by
      refine squeeze_zero (fun m ↦ by positivity) (fun m ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hle : (m : ℝ) + 1 ≤ (φ m : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (hφ_mono.id_le m)
      exact one_div_le_one_div_of_le (by positivity) hle
    have hw_dist_lim : Tendsto (fun m : ℕ ↦ dist (x (φ m) (i + 1)) (w m)) atTop (𝓝 0) :=
      squeeze_zero (fun m ↦ dist_nonneg) (fun m ↦ (hw_dist m).le) hinv_lim
    have hw_lim : Tendsto w atTop (𝓝 (z (i + 1))) := by
      have h1 := hz_tendsto (i + 1) (Nat.succ_le_of_lt hi)
      rw [tendsto_iff_dist_tendsto_zero] at h1 ⊢
      refine squeeze_zero (fun m ↦ dist_nonneg) (fun m ↦ ?_) (by simpa using h1.add hw_dist_lim)
      calc dist (w m) (z (i + 1))
          ≤ dist (w m) (x (φ m) (i + 1)) + dist (x (φ m) (i + 1)) (z (i + 1)) :=
            dist_triangle _ _ _
        _ = dist (x (φ m) (i + 1)) (z (i + 1)) + dist (x (φ m) (i + 1)) (w m) := by
            rw [dist_comm (w m), add_comm]
    exact hG.mem_of_tendsto (hz_tendsto i (Nat.le_of_lt hi)) hw_lim hw_mem
  have hev : ∀ᶠ m in atTop, ∀ i ≤ k, dist (z i) (x (φ m) i) < ε := by
    have hfin : ∀ j : Fin (k + 1), ∀ᶠ m in atTop, dist (z j) (x (φ m) j) < ε := by
      intro j
      have hlim := (tendsto_iff_dist_tendsto_zero.mp (hz_tendsto j (Nat.le_of_lt_succ j.isLt)))
      have hlim' : Tendsto (fun m : ℕ ↦ dist (z j) (x (φ m) j)) atTop (𝓝 0) := by
        simpa only [dist_comm] using hlim
      exact hlim'.eventually (gt_mem_nhds hε)
    filter_upwards [eventually_all.mpr hfin] with m hm i hi
    exact hm ⟨i, Nat.lt_succ_of_le hi⟩
  obtain ⟨m, hm⟩ := hev.exists
  obtain ⟨i, hi, hge⟩ := hx_no (φ m) z hz_orb
  exact not_lt_of_ge hge (hm i hi)

end FiniteChainShadowing

/-! ### Shadowing between `F` and the shift on `\underleftarrow{\lim} \underleftarrow{F}` -/

section InverseLimitShadowing

/-- If `diam(X) ≤ 1`, `F : X → 2^X` is upper hemicontinuous with nonempty closed values, and the
shift map on `MahavierLimit (invSetValued F)` has shadowing, then `F` has shadowing (generalizes
Theorem 3.2 without requiring surjectivity of `F`). -/
theorem setValuedHasShadowing_of_mahavierShift_inv {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : X → Set X} (hdiam : Metric.diam (Set.univ : Set X) ≤ 1)
    (hFcl : IsNonemptyClosedValued F) (hF : UpperHemicontinuous F)
    (hshad : Dynamics.HasShadowing (mahavierShift (F := invSetValued F))) :
    SetValuedHasShadowing F := by
  intro ε hε
  obtain ⟨δ, hδ, hsh⟩ := (Dynamics.hasShadowing_iff.mp hshad) (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  let M : ℕ := N₀ + 1
  have hM_lt : 1 / ((M : ℝ) + 2) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < δ * (N₀ : ℝ) := ((div_lt_iff₀ hδ).mp hN₀).trans_eq (mul_comm _ _)
    have h2 : (N₀ : ℝ) ≤ (M : ℝ) + 2 := by
      simp only [M, Nat.cast_add, Nat.cast_one]
      linarith
    nlinarith
  let δ' : ℝ := min (δ / 3) (ε / 2)
  have hδ' : 0 < δ' := lt_min (by positivity) (half_pos hε)
  obtain ⟨η, hη, hchain⟩ :=
    exists_delta_chain_shadowed_of_upperHemicontinuous hFcl hF hδ' (M + 1)
  refine ⟨η, hη, fun y hy ↦ ?_⟩
  choose g hg using fun x ↦ (hFcl x).1
  have hex_orbit : ∀ i : ℕ, ∃ u : ℕ → X, IsSetValuedFiniteOrbit F (M + 1) u ∧
      ∀ j ≤ M + 1, dist (u j) (y (i + j)) < δ' := by
    intro i
    refine hchain (fun j ↦ y (i + j)) fun j hj ↦ ?_
    simpa only [Nat.add_assoc] using hy (i + j)
  choose u hu_orb hu_dist using hex_orbit
  let x : ℕ → MahavierLimit (invSetValued F) := fun i ↦
    { seq := extendOrbit g (M + 1) (u i)
      mem := fun j ↦ extendOrbit_isSetValuedOrbit hg (hu_orb i) j }
  have hx_seq_eq : ∀ (i j : ℕ), j ≤ M + 1 → (x i).seq j = u i j := fun i j hj ↦
    extendOrbit_eq_of_le g (M + 1) (u i) hj
  have hx_pseudo : Dynamics.IsDeltaPseudoOrbit (mahavierShift (F := invSetValued F)) δ x := by
    rw [Dynamics.isDeltaPseudoOrbit_iff]
    intro i
    refine dist_mahavierLimit_lt_of_bound hdiam hM_lt fun j hj ↦ ?_
    have h1 : dist ((x i).seq (j + 1)) (y (i + (j + 1))) < δ' := by
      rw [hx_seq_eq i (j + 1) (by omega)]
      exact hu_dist i (j + 1) (by omega)
    have h2 : dist ((x (i + 1)).seq j) (y ((i + 1) + j)) < δ' := by
      rw [hx_seq_eq (i + 1) j (by omega)]
      exact hu_dist (i + 1) j (by omega)
    have hstep : dist ((mahavierShift (F := invSetValued F) (x i)).seq j) ((x (i + 1)).seq j) <
        2 * δ' := by
      rw [mahavierShift_seq]
      calc dist ((x i).seq (j + 1)) ((x (i + 1)).seq j)
          ≤ dist ((x i).seq (j + 1)) (y (i + (j + 1))) +
              dist ((x (i + 1)).seq j) (y (i + (j + 1))) :=
            dist_triangle_right _ _ _
        _ = dist ((x i).seq (j + 1)) (y (i + (j + 1))) +
              dist ((x (i + 1)).seq j) (y ((i + 1) + j)) := by
            rw [show i + (j + 1) = (i + 1) + j by omega]
        _ < δ' + δ' := add_lt_add h1 h2
        _ = 2 * δ' := by ring
    have hj_pos : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have h2d : 2 * δ' < δ := by
      have : δ' ≤ δ / 3 := min_le_left _ _
      linarith
    calc dist ((mahavierShift (F := invSetValued F) (x i)).seq j) ((x (i + 1)).seq j) /
            ((j : ℝ) + 1)
        ≤ dist ((mahavierShift (F := invSetValued F) (x i)).seq j) ((x (i + 1)).seq j) :=
          div_le_self dist_nonneg hj_pos
      _ < 2 * δ' := hstep
      _ < δ := h2d
  obtain ⟨z, hz⟩ := hsh x hx_pseudo
  refine ⟨z.seq, fun i ↦ z.mem i, fun i ↦ ?_⟩
  have h0 : dist (z.seq i) ((x i).seq 0) < ε / 2 := by
    have hseq : z.seq i = ((mahavierShift (F := invSetValued F))^[i] z).seq 0 := by
      rw [mahavierShift_iterate_seq, Nat.zero_add]
    rw [hseq]
    exact lt_of_le_of_lt (dist_seq_zero_le_dist _ _) (hz i)
  have h1 : dist ((x i).seq 0) (y i) < ε / 2 := by
    rw [hx_seq_eq i 0 (Nat.zero_le _)]
    have h0' : dist (u i 0) (y i) < δ' := by simpa using hu_dist i 0 (Nat.zero_le _)
    exact lt_of_lt_of_le h0' (min_le_right _ _)
  calc dist (z.seq i) (y i)
      ≤ dist (z.seq i) ((x i).seq 0) + dist ((x i).seq 0) (y i) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h0 h1
    _ = ε := add_halves ε

/-- If `diam(X) ≤ 1` and `F : X → Set X` has shadowing, then the shift map on
`MahavierLimit (invSetValued F)` has shadowing (generalizes Theorem 3.3 without requiring
upper hemicontinuity, closedness, or surjectivity of `F`). -/
theorem mahavierShift_inv_hasShadowing {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : X → Set X} (hdiam : Metric.diam (Set.univ : Set X) ≤ 1)
    (hshad : SetValuedHasShadowing F) :
    Dynamics.HasShadowing (mahavierShift (F := invSetValued F)) := by
  rw [Dynamics.hasShadowing_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  have hM_lt : 1 / ((M : ℝ) + 2) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < ε * (M : ℝ) := ((div_lt_iff₀ hε).mp hM).trans_eq (mul_comm _ _)
    nlinarith
  obtain ⟨δ₀, hδ₀, hsh⟩ := hshad (ε / 2) (half_pos hε)
  let δ : ℝ := min δ₀ (ε / ((M : ℝ) + 1))
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  let w : ℕ → X := fun i ↦ (x i).seq 0
  have hx_pseudo_apply := Dynamics.isDeltaPseudoOrbit_iff.mp hx
  have hw_pseudo : IsSetValuedDeltaPseudoOrbit F δ₀ w := by
    intro i
    have h0 : dist ((mahavierShift (F := invSetValued F) (x i)).seq 0) ((x (i + 1)).seq 0) /
        (((0 : ℕ) : ℝ) + 1) < δ :=
      lt_of_le_of_lt (dist_seq_div_le_dist (mahavierShift (F := invSetValued F) (x i))
        (x (i + 1)) 0) (hx_pseudo_apply i)
    rw [mahavierShift_seq] at h0
    norm_num at h0
    have hmem : (x i).seq 1 ∈ F (w i) := (x i).mem 0
    calc Metric.infDist (w (i + 1)) (F (w i))
        ≤ dist (w (i + 1)) ((x i).seq 1) := Metric.infDist_le_dist_of_mem hmem
      _ = dist ((x i).seq 1) ((x (i + 1)).seq 0) := dist_comm _ _
      _ < δ := h0
      _ ≤ δ₀ := min_le_left _ _
  obtain ⟨zSeq, hz_orb, hz_dist⟩ := hsh w hw_pseudo
  let z : MahavierLimit (invSetValued F) := ⟨zSeq, hz_orb⟩
  refine ⟨z, fun i ↦ ?_⟩
  refine dist_mahavierLimit_lt_of_bound hdiam hM_lt fun j hj ↦ ?_
  have hdiag : dist ((x i).seq j) ((x (i + j)).seq 0) ≤ δ * ((j : ℝ) * ((j : ℝ) + 1) / 2) :=
    diagonal_dist_bound hx j i
  have hnum : dist (((mahavierShift (F := invSetValued F))^[i] z).seq j) ((x i).seq j) <
      ε / 2 + δ * ((j : ℝ) * ((j : ℝ) + 1) / 2) := by
    rw [mahavierShift_iterate_seq, Nat.add_comm j i]
    calc dist (zSeq (i + j)) ((x i).seq j)
        ≤ dist (zSeq (i + j)) (w (i + j)) + dist ((x (i + j)).seq 0) ((x i).seq j) :=
          dist_triangle _ _ _
      _ = dist (zSeq (i + j)) (w (i + j)) + dist ((x i).seq j) ((x (i + j)).seq 0) := by
          rw [dist_comm ((x (i + j)).seq 0)]
      _ < ε / 2 + δ * ((j : ℝ) * ((j : ℝ) + 1) / 2) :=
          add_lt_add_of_lt_of_le (hz_dist (i + j)) hdiag
  have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hj_ge_one : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hterm1 : (ε / 2) / ((j : ℝ) + 1) ≤ ε / 2 := div_le_self (by positivity) hj_ge_one
  have hterm2 : (δ * ((j : ℝ) * ((j : ℝ) + 1) / 2)) / ((j : ℝ) + 1) ≤ ε / 2 := by
    have heq : (δ * ((j : ℝ) * ((j : ℝ) + 1) / 2)) / ((j : ℝ) + 1) = δ * (j : ℝ) / 2 := by
      field_simp [hj_pos.ne']
    rw [heq]
    have hδ_le : δ ≤ ε / ((M : ℝ) + 1) := min_le_right _ _
    have hj_le : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
    have hmul : δ * (j : ℝ) ≤ ε := by
      calc δ * (j : ℝ)
          ≤ (ε / ((M : ℝ) + 1)) * (M : ℝ) :=
            mul_le_mul hδ_le hj_le (Nat.cast_nonneg j) (by positivity)
        _ = ε * ((M : ℝ) / ((M : ℝ) + 1)) := by ring
        _ ≤ ε * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ hε.le
            rw [div_le_one (by positivity)]
            linarith
        _ = ε := mul_one ε
    linarith
  calc dist (((mahavierShift (F := invSetValued F))^[i] z).seq j) ((x i).seq j) / ((j : ℝ) + 1)
      < (ε / 2 + δ * ((j : ℝ) * ((j : ℝ) + 1) / 2)) / ((j : ℝ) + 1) :=
        div_lt_div_of_pos_right hnum hj_pos
    _ = (ε / 2) / ((j : ℝ) + 1) + (δ * ((j : ℝ) * ((j : ℝ) + 1) / 2)) / ((j : ℝ) + 1) :=
        add_div _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hterm1 hterm2
    _ = ε := add_halves ε

/-- When `diam(X) ≤ 1`, an upper hemicontinuous set-valued map `F : X → 2^X` has shadowing if and
only if the shift on `MahavierLimit (invSetValued F)` has shadowing (generalizes Corollary 3.4
without requiring surjectivity of `F`). -/
theorem setValuedHasShadowing_iff_mahavierShift_inv {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : X → Set X} (hdiam : Metric.diam (Set.univ : Set X) ≤ 1)
    (hFcl : IsNonemptyClosedValued F) (hF : UpperHemicontinuous F) :
    SetValuedHasShadowing F ↔ Dynamics.HasShadowing (mahavierShift (F := invSetValued F)) :=
  ⟨mahavierShift_inv_hasShadowing hdiam,
    setValuedHasShadowing_of_mahavierShift_inv hdiam hFcl hF⟩

/-- Dual equivalence: when `diam(X) ≤ 1` and `F : X → 2^X` is surjective and upper hemicontinuous,
`invSetValued F` has shadowing if and only if the shift on `MahavierLimit F` has shadowing. -/
theorem invSetValued_hasShadowing_iff_mahavierShift {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : X → Set X} (hdiam : Metric.diam (Set.univ : Set X) ≤ 1)
    (hFcl : IsNonemptyClosedValued F) (hF : UpperHemicontinuous F)
    (hsurj : ∀ x : X, ∃ y : X, x ∈ F y) :
    SetValuedHasShadowing (invSetValued F) ↔ Dynamics.HasShadowing (mahavierShift (F := F)) := by
  have hG : HasClosedGraph F := hasClosedGraph_of_upperHemicontinuous hF (fun x ↦ (hFcl x).2)
  have hInvCl : IsNonemptyClosedValued (invSetValued F) :=
    isNonemptyClosedValued_invSetValued hG hsurj
  have hInvUHC : UpperHemicontinuous (invSetValued F) := upperHemicontinuous_invSetValued hG
  have hiff := setValuedHasShadowing_iff_mahavierShift_inv hdiam hInvCl hInvUHC
  have hinv : invSetValued (invSetValued F) = F := invSetValued_invSetValued F
  exact hinv ▸ hiff

end InverseLimitShadowing

/-! ### Assumption-free equivalence between `F` and `\underleftarrow{F}` -/

section Equivalence

/-- One-way transfer of shadowing from `F` to `invSetValued F` via witness reversal and diagonal
compactness. -/
private lemma setValuedHasShadowing_invSetValued_of_setValuedHasShadowing {X : Type*}
    [MetricSpace X] [CompactSpace X] {F : X → Set X} (hG : HasClosedGraph F)
    (hFcl : IsNonemptyClosedValued F) (hsurj : ∀ x : X, ∃ y : X, x ∈ F y)
    (hshad : SetValuedHasShadowing F) :
    SetValuedHasShadowing (invSetValued F) := by
  intro ε hε
  let ε' : ℝ := ε / 2
  have hε' : 0 < ε' := half_pos hε
  let ε₀ : ℝ := ε' / 2
  have hε₀ : 0 < ε₀ := half_pos hε'
  obtain ⟨δ₀, hδ₀, hfin⟩ := exists_finiteOrbit_shadowing_deltaChain hFcl hshad hε₀
  let δ : ℝ := min δ₀ ε₀
  have hδ : 0 < δ := lt_min hδ₀ hε₀
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hne_inv : ∀ i : ℕ, (invSetValued F (x i)).Nonempty := fun i ↦ by
    obtain ⟨y, hy⟩ := hsurj (x i)
    exact ⟨y, mem_invSetValued_iff.mpr hy⟩
  have hex_y : ∀ i : ℕ, ∃ y ∈ invSetValued F (x i), dist (x (i + 1)) y < δ := fun i ↦
    (Metric.infDist_lt_iff (hne_inv i)).mp (hx i)
  choose y hy_mem hy_dist using hex_y
  let w : ℕ → ℕ → X := fun N j ↦ if j ≤ N then y (N - j) else x 0
  have hw_chain : ∀ N : ℕ, IsSetValuedDeltaChain F δ₀ (N + 1) (w N) := by
    intro N j hj
    by_cases hjN : j < N
    · have hwj : w N j = y (N - j) := ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (by omega))
      have hwj1 : w N (j + 1) = y (N - (j + 1)) :=
        ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (by omega))
      rw [hwj, hwj1]
      have hmem : x (N - j) ∈ F (y (N - j)) := hy_mem (N - j)
      calc Metric.infDist (y (N - (j + 1))) (F (y (N - j)))
          ≤ dist (y (N - (j + 1))) (x (N - j)) := Metric.infDist_le_dist_of_mem hmem
        _ = dist (x ((N - (j + 1)) + 1)) (y (N - (j + 1))) := by
            rw [show (N - (j + 1)) + 1 = N - j by omega, dist_comm]
        _ < δ := hy_dist (N - (j + 1))
        _ ≤ δ₀ := min_le_left _ _
    · have hj_eq : j = N := by omega
      subst hj_eq
      have hwN : w j j = y 0 := by simp [w]
      have hwN1 : w j (j + 1) = x 0 :=
        ite_eq_right_iff.mpr fun hle ↦ False.elim (Nat.not_succ_le_self j hle)
      rw [hwN, hwN1, Metric.infDist_zero_of_mem (mem_invSetValued_iff.mp (hy_mem 0))]
      exact hδ₀
  have hex_u : ∀ N : ℕ, ∃ u : ℕ → X, IsSetValuedFiniteOrbit F (N + 1) u ∧
      ∀ j ≤ N + 1, dist (u j) (w N j) < ε₀ := fun N ↦ hfin (N + 1) (w N) (hw_chain N)
  choose u hu_orb hu_dist using hex_u
  let ζ : ℕ → ℕ → X := fun N i ↦ u N (N + 1 - i)
  have hζ_orb : ∀ (N i : ℕ), i ≤ N → ζ N i ∈ F (ζ N (i + 1)) := by
    intro N i hi
    have heq : N + 1 - i = (N - i) + 1 := by omega
    have heq1 : N + 1 - (i + 1) = N - i := by omega
    simp only [ζ, heq, heq1]
    exact hu_orb N (N - i) (by omega)
  have hζ_dist : ∀ (N i : ℕ), i ≤ N + 1 → dist (ζ N i) (x i) < ε' := by
    intro N i hi
    by_cases hi0 : i = 0
    · subst hi0
      have hw0 : w N (N + 1) = x 0 :=
        ite_eq_right_iff.mpr fun hle ↦ False.elim (Nat.not_succ_le_self N hle)
      calc dist (ζ N 0) (x 0)
          = dist (u N (N + 1)) (w N (N + 1)) := by simp [ζ, hw0]
        _ < ε₀ := hu_dist N (N + 1) le_rfl
        _ < ε' := half_lt_self hε'
    · have hleN : N + 1 - i ≤ N := by omega
      have hw_eq : w N (N + 1 - i) = y (i - 1) := by
        have hif : w N (N + 1 - i) = y (N - (N + 1 - i)) :=
          ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hleN)
        rw [hif, show N - (N + 1 - i) = i - 1 by omega]
      calc dist (ζ N i) (x i)
          ≤ dist (u N (N + 1 - i)) (w N (N + 1 - i)) + dist (w N (N + 1 - i)) (x i) :=
            dist_triangle _ _ _
        _ = dist (u N (N + 1 - i)) (w N (N + 1 - i)) + dist (x ((i - 1) + 1)) (y (i - 1)) := by
            rw [hw_eq, dist_comm (y (i - 1)), show (i - 1) + 1 = i by omega]
        _ < ε₀ + δ := add_lt_add (hu_dist N (N + 1 - i) (by omega)) (hy_dist (i - 1))
        _ ≤ ε₀ + ε₀ := add_le_add_right (min_le_right _ _) _
        _ = ε' := add_halves ε'
  obtain ⟨z, _, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.tendsto_subseq (fun N ↦ Set.mem_univ (ζ N))
  have hz_tendsto : ∀ i : ℕ, Tendsto (fun k : ℕ ↦ ζ (φ k) i) atTop (𝓝 (z i)) := fun i ↦
    (tendsto_pi_nhds.mp hφ_lim) i
  refine ⟨z, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hshift0 : Tendsto (fun k : ℕ ↦ ζ (φ (k + i)) i) atTop (𝓝 (z i)) :=
      (hz_tendsto i).comp (tendsto_add_atTop_nat i)
    have hshift1 : Tendsto (fun k : ℕ ↦ ζ (φ (k + i)) (i + 1)) atTop (𝓝 (z (i + 1))) :=
      (hz_tendsto (i + 1)).comp (tendsto_add_atTop_nat i)
    have hmem_k : ∀ k : ℕ, ζ (φ (k + i)) i ∈ F (ζ (φ (k + i)) (i + 1)) := by
      intro k
      refine hζ_orb (φ (k + i)) i ?_
      exact le_trans (Nat.le_add_left i k) (hφ_mono.id_le (k + i))
    exact hG.mem_of_tendsto hshift1 hshift0 hmem_k
  · have hshift : Tendsto (fun k : ℕ ↦ ζ (φ (k + i)) i) atTop (𝓝 (z i)) :=
      (hz_tendsto i).comp (tendsto_add_atTop_nat i)
    have hdist_lim : Tendsto (fun k : ℕ ↦ dist (ζ (φ (k + i)) i) (x i)) atTop
        (𝓝 (dist (z i) (x i))) :=
      (continuous_id.dist continuous_const).continuousAt.tendsto.comp hshift
    have hle_k : ∀ k : ℕ, dist (ζ (φ (k + i)) i) (x i) ≤ ε' := by
      intro k
      refine (hζ_dist (φ (k + i)) i ?_).le
      have hi_le : i ≤ φ (k + i) := le_trans (Nat.le_add_left i k) (hφ_mono.id_le (k + i))
      omega
    exact lt_of_le_of_lt (le_of_tendsto' hdist_lim hle_k) (half_lt_self hε)

/-- For a surjective upper hemicontinuous set-valued map `F : X → 2^X` on a compact metric space
(without diameter, continuity, or openness assumptions), `F` has shadowing if and only if
`invSetValued F` has shadowing. -/
theorem setValuedHasShadowing_iff_invSetValued {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : X → Set X} (hFcl : IsNonemptyClosedValued F) (hF : UpperHemicontinuous F)
    (hsurj : ∀ x : X, ∃ y : X, x ∈ F y) :
    SetValuedHasShadowing F ↔ SetValuedHasShadowing (invSetValued F) := by
  have hG : HasClosedGraph F := hasClosedGraph_of_upperHemicontinuous hF (fun x ↦ (hFcl x).2)
  have hInvG : HasClosedGraph (invSetValued F) := hasClosedGraph_invSetValued hG
  have hInvCl : IsNonemptyClosedValued (invSetValued F) :=
    isNonemptyClosedValued_invSetValued hG hsurj
  have hInvSurj : ∀ x : X, ∃ y : X, x ∈ invSetValued F y := fun x ↦ (hFcl x).1
  refine ⟨setValuedHasShadowing_invSetValued_of_setValuedHasShadowing hG hFcl hsurj, fun hinv ↦ ?_⟩
  have hback :=
    setValuedHasShadowing_invSetValued_of_setValuedHasShadowing hInvG hInvCl hInvSurj hinv
  rwa [invSetValued_invSetValued] at hback

/-- Four-way equivalence of shadowing for a surjective upper hemicontinuous set-valued map `F`,
its inverse set-valued map `invSetValued F`, and the shifts on `MahavierLimit (invSetValued F)`
and `MahavierLimit F` when `diam(X) ≤ 1`. -/
theorem shadowing_tfae {X : Type*} [MetricSpace X] [CompactSpace X] {F : X → Set X}
    (hdiam : Metric.diam (Set.univ : Set X) ≤ 1)
    (hFcl : IsNonemptyClosedValued F) (hF : UpperHemicontinuous F)
    (hsurj : ∀ x : X, ∃ y : X, x ∈ F y) :
    List.TFAE [
      SetValuedHasShadowing F,
      SetValuedHasShadowing (invSetValued F),
      Dynamics.HasShadowing (mahavierShift (F := invSetValued F)),
      Dynamics.HasShadowing (mahavierShift (F := F))
    ] := by
  tfae_have 1 ↔ 2 := setValuedHasShadowing_iff_invSetValued hFcl hF hsurj
  tfae_have 1 ↔ 3 := setValuedHasShadowing_iff_mahavierShift_inv hdiam hFcl hF
  tfae_have 2 ↔ 4 := invSetValued_hasShadowing_iff_mahavierShift hdiam hFcl hF hsurj
  tfae_finish

end Equivalence

end Papers.arxiv_2607_17325
