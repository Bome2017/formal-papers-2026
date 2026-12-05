module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Deng, Kenneth W. Shum, "From Lecture
   Notes to Lean: Formalizing a Textbook on Probability Theory", arXiv:2607.27298,
   https://arxiv.org/abs/2607.27298. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2607_27298.RiemannStieltjes

/-!
# Riemann–Stieltjes Interval Additivity Theorems

Formalizes both the valid whole-to-subinterval additivity theorem and the repaired
subinterval-to-whole additivity theorems under explicit standing hypotheses for the
partition-based Riemann–Stieltjes integral, complementing the counterexample to textbook
Theorem 1.2 in `Papers.arxiv_2607_27298.RiemannStieltjes`
(`main.tex:305-332`, `arXiv:2607.27298`).

## Main results

* `Papers.arxiv_2607_27298.riemannStieltjesIntegrable_left_of_whole` and
  `Papers.arxiv_2607_27298.riemannStieltjesIntegrable_right_of_whole`: integrability on
  `[a, b]` implies integrability on `[a, c]` and `[c, b]` for `a < c < b`.
* `Papers.arxiv_2607_27298.riemannStieltjesIntegral_add_adjacent`: valid whole-to-subinterval
  additivity (`∫_a^b f dα = ∫_a^c f dα + ∫_c^b f dα`).
* `Papers.arxiv_2607_27298.hasRiemannStieltjesIntegral_join_of_continuousAt_integrand`:
  repaired local-to-global additivity when `f` is continuous at `c` and `α` is monotone on
  `[a, b]` (`main.tex:322-326`).
* `Papers.arxiv_2607_27298.hasRiemannStieltjesIntegral_join_of_continuousAt_integrator`:
  repaired local-to-global additivity when `α` is continuous at `c` and `f` is bounded on
  `[a, b]` (`main.tex:322-326`).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2607_27298

section WholeToSubintervalAdditivity

private theorem uniform_mesh_lt_of_ge {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) {m : ℕ}
    (hm : Nat.floor ((b - a) / δ) + 1 ≤ m) :
    (IntervalPartition.uniform hab (m + 1) (Nat.succ_pos m)).mesh < δ := by
  rw [IntervalPartition.mesh_uniform]
  have hlt : (b - a) / δ < ((Nat.floor ((b - a) / δ) + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((b - a) / δ)
  have hle : ((Nat.floor ((b - a) / δ) + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast le_trans hm (Nat.le_succ m)
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [div_lt_iff₀ hm_pos]
  rw [div_lt_iff₀ hδ] at hlt
  nlinarith

private theorem riemannStieltjesIntegrable_of_cauchy_pair {f α : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcauchy_pair : ∀ ε > 0, ∃ δ > 0,
      ∀ (P P' : IntervalPartition a b) (t : Fin P.n → ℝ) (t' : Fin P'.n → ℝ),
        P.mesh < δ → P'.mesh < δ → P.IsTagFor t → P'.IsTagFor t' →
        |riemannStieltjesSum f α P t - riemannStieltjesSum f α P' t'| < ε) :
    RiemannStieltjesIntegrable f α a b := by
  let u : ℕ → ℝ := fun n ↦
    let P := IntervalPartition.uniform hab (n + 1) (Nat.succ_pos n)
    riemannStieltjesSum f α P P.leftTag
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ, hδ, hpair⟩ := hcauchy_pair ε hε
    refine ⟨Nat.floor ((b - a) / δ) + 1, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    exact hpair _ _ _ _ (uniform_mesh_lt_of_ge hab hδ hm) (uniform_mesh_lt_of_ge hab hδ hn)
      (IntervalPartition.isTagFor_leftTag _) (IntervalPartition.isTagFor_leftTag _)
  obtain ⟨I, hI⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  rw [riemannStieltjesIntegrable_iff]
  refine ⟨I, hasRiemannStieltjesIntegral_iff.mpr ⟨hab, fun ε hε ↦ ?_⟩⟩
  obtain ⟨δ, hδ, hpair⟩ := hcauchy_pair (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hI (ε / 2) (half_pos hε)
  let N : ℕ := max N₁ (Nat.floor ((b - a) / δ) + 1)
  have hN_mesh := uniform_mesh_lt_of_ge hab hδ (le_max_right N₁ _)
  refine ⟨δ, hδ, fun P t hm ht ↦ ?_⟩
  have h1 := hpair P (IntervalPartition.uniform hab (N + 1) (Nat.succ_pos N)) t
    (IntervalPartition.uniform hab (N + 1) (Nat.succ_pos N)).leftTag hm hN_mesh ht
    (IntervalPartition.isTagFor_leftTag _)
  have h2 : |u N - I| < ε / 2 := by
    simpa [Real.dist_eq] using hN₁ N (le_max_left _ _)
  have hsub : riemannStieltjesSum f α P t - I =
      (riemannStieltjesSum f α P t - u N) + (u N - I) := by ring
  calc |riemannStieltjesSum f α P t - I|
      ≤ |riemannStieltjesSum f α P t - u N| + |u N - I| := by
          rw [hsub]; exact abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- **Valid whole-to-subinterval integrability (left half)**: if `f` is Riemann–Stieltjes
integrable with respect to `α` on `[a, b]` and `a < c < b`, then `f` is integrable on `[a, c]`. -/
theorem riemannStieltjesIntegrable_left_of_whole {f α : ℝ → ℝ} {a c b I : ℝ}
    (hac : a < c) (hcb : c < b) (hI : HasRiemannStieltjesIntegral f α a b I) :
    RiemannStieltjesIntegrable f α a c := by
  refine riemannStieltjesIntegrable_of_cauchy_pair hac fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hclose⟩ := (hasRiemannStieltjesIntegral_iff.mp hI).2 (ε / 2) (half_pos hε)
  obtain ⟨P₂, hP₂⟩ := IntervalPartition.exists_mesh_lt hcb hδ
  refine ⟨δ, hδ, fun P₁ P₁' t₁ t₁' hm₁ hm₁' ht₁ ht₁' ↦ ?_⟩
  have e1 := hclose (P₁.append P₂) (IntervalPartition.appendTag t₁ P₂.leftTag)
    (lt_of_le_of_lt (IntervalPartition.mesh_append_le P₁ P₂) (max_lt hm₁ hP₂))
    (IntervalPartition.isTagFor_append ht₁ P₂.isTagFor_leftTag)
  have e2 := hclose (P₁'.append P₂) (IntervalPartition.appendTag t₁' P₂.leftTag)
    (lt_of_le_of_lt (IntervalPartition.mesh_append_le P₁' P₂) (max_lt hm₁' hP₂))
    (IntervalPartition.isTagFor_append ht₁' P₂.isTagFor_leftTag)
  rw [riemannStieltjesSum_append] at e1 e2
  have hdiff : riemannStieltjesSum f α P₁ t₁ - riemannStieltjesSum f α P₁' t₁' =
      (riemannStieltjesSum f α P₁ t₁ + riemannStieltjesSum f α P₂ P₂.leftTag - I) -
        (riemannStieltjesSum f α P₁' t₁' + riemannStieltjesSum f α P₂ P₂.leftTag - I) := by
    ring
  calc |riemannStieltjesSum f α P₁ t₁ - riemannStieltjesSum f α P₁' t₁'|
      ≤ |riemannStieltjesSum f α P₁ t₁ + riemannStieltjesSum f α P₂ P₂.leftTag - I| +
        |riemannStieltjesSum f α P₁' t₁' + riemannStieltjesSum f α P₂ P₂.leftTag - I| := by
          rw [hdiff]
          exact abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add e1 e2
    _ = ε := add_halves ε

/-- **Valid whole-to-subinterval integrability (right half)**: if `f` is Riemann–Stieltjes
integrable with respect to `α` on `[a, b]` and `a < c < b`, then `f` is integrable on `[c, b]`. -/
theorem riemannStieltjesIntegrable_right_of_whole {f α : ℝ → ℝ} {a c b I : ℝ}
    (hac : a < c) (hcb : c < b) (hI : HasRiemannStieltjesIntegral f α a b I) :
    RiemannStieltjesIntegrable f α c b := by
  refine riemannStieltjesIntegrable_of_cauchy_pair hcb fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hclose⟩ := (hasRiemannStieltjesIntegral_iff.mp hI).2 (ε / 2) (half_pos hε)
  obtain ⟨P₁, hP₁⟩ := IntervalPartition.exists_mesh_lt hac hδ
  refine ⟨δ, hδ, fun P₂ P₂' t₂ t₂' hm₂ hm₂' ht₂ ht₂' ↦ ?_⟩
  have e1 := hclose (P₁.append P₂) (IntervalPartition.appendTag P₁.leftTag t₂)
    (lt_of_le_of_lt (IntervalPartition.mesh_append_le P₁ P₂) (max_lt hP₁ hm₂))
    (IntervalPartition.isTagFor_append P₁.isTagFor_leftTag ht₂)
  have e2 := hclose (P₁.append P₂') (IntervalPartition.appendTag P₁.leftTag t₂')
    (lt_of_le_of_lt (IntervalPartition.mesh_append_le P₁ P₂') (max_lt hP₁ hm₂'))
    (IntervalPartition.isTagFor_append P₁.isTagFor_leftTag ht₂')
  rw [riemannStieltjesSum_append] at e1 e2
  have hdiff : riemannStieltjesSum f α P₂ t₂ - riemannStieltjesSum f α P₂' t₂' =
      (riemannStieltjesSum f α P₁ P₁.leftTag + riemannStieltjesSum f α P₂ t₂ - I) -
        (riemannStieltjesSum f α P₁ P₁.leftTag + riemannStieltjesSum f α P₂' t₂' - I) := by
    ring
  calc |riemannStieltjesSum f α P₂ t₂ - riemannStieltjesSum f α P₂' t₂'|
      ≤ |riemannStieltjesSum f α P₁ P₁.leftTag + riemannStieltjesSum f α P₂ t₂ - I| +
        |riemannStieltjesSum f α P₁ P₁.leftTag + riemannStieltjesSum f α P₂' t₂' - I| := by
          rw [hdiff]
          exact abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add e1 e2
    _ = ε := add_halves ε

/-- **Valid whole-to-subinterval additivity (`main.tex:307-331`)**: if `a < c < b` and `f` is
Riemann–Stieltjes integrable on `[a, b]`, then `f` is integrable on `[a, c]` and `[c, b]`, and
`∫_a^b f dα = ∫_a^c f dα + ∫_c^b f dα`. -/
theorem riemannStieltjesIntegral_add_adjacent {f α : ℝ → ℝ} {a c b : ℝ}
    (hac : a < c) (hcb : c < b) (h : RiemannStieltjesIntegrable f α a b) :
    RiemannStieltjesIntegrable f α a c ∧
    RiemannStieltjesIntegrable f α c b ∧
    riemannStieltjesIntegral f α a b =
      riemannStieltjesIntegral f α a c + riemannStieltjesIntegral f α c b := by
  have hwhole := h.hasIntegral
  have hleft_int := riemannStieltjesIntegrable_left_of_whole hac hcb hwhole
  have hright_int := riemannStieltjesIntegrable_right_of_whole hac hcb hwhole
  have hleft := hleft_int.hasIntegral
  have hright := hright_int.hasIntegral
  refine ⟨hleft_int, hright_int, ?_⟩
  by_contra hne
  set I := riemannStieltjesIntegral f α a b
  set I₁ := riemannStieltjesIntegral f α a c
  set I₂ := riemannStieltjesIntegral f α c b
  have hpos : 0 < |I - (I₁ + I₂)| / 3 := by positivity
  obtain ⟨δ, hδ, hε⟩ := (hasRiemannStieltjesIntegral_iff.mp hwhole).2 _ hpos
  obtain ⟨δ₁, hδ₁, hε₁⟩ := (hasRiemannStieltjesIntegral_iff.mp hleft).2 _ hpos
  obtain ⟨δ₂, hδ₂, hε₂⟩ := (hasRiemannStieltjesIntegral_iff.mp hright).2 _ hpos
  let δ₀ : ℝ := min δ (min δ₁ δ₂)
  have hδ₀ : 0 < δ₀ := lt_min hδ (lt_min hδ₁ hδ₂)
  obtain ⟨P₁, hP₁⟩ := IntervalPartition.exists_mesh_lt hac hδ₀
  obtain ⟨P₂, hP₂⟩ := IntervalPartition.exists_mesh_lt hcb hδ₀
  have hm₁ : P₁.mesh < δ₁ :=
    lt_of_lt_of_le hP₁ (le_trans (min_le_right _ _) (min_le_left _ _))
  have hm₂ : P₂.mesh < δ₂ :=
    lt_of_lt_of_le hP₂ (le_trans (min_le_right _ _) (min_le_right _ _))
  have hm : (P₁.append P₂).mesh < δ :=
    lt_of_le_of_lt (IntervalPartition.mesh_append_le P₁ P₂)
      (max_lt (lt_of_lt_of_le hP₁ (min_le_left _ _)) (lt_of_lt_of_le hP₂ (min_le_left _ _)))
  have e := hε (P₁.append P₂) (IntervalPartition.appendTag P₁.leftTag P₂.leftTag) hm
    (IntervalPartition.isTagFor_append P₁.isTagFor_leftTag P₂.isTagFor_leftTag)
  rw [riemannStieltjesSum_append] at e
  have e1 := hε₁ P₁ P₁.leftTag hm₁ P₁.isTagFor_leftTag
  have e2 := hε₂ P₂ P₂.leftTag hm₂ P₂.isTagFor_leftTag
  set S₁ := riemannStieltjesSum f α P₁ P₁.leftTag
  set S₂ := riemannStieltjesSum f α P₂ P₂.leftTag
  have htri : |I - (I₁ + I₂)| ≤ |S₁ + S₂ - I| + |S₁ - I₁| + |S₂ - I₂| := by
    have hdecomp : I - (I₁ + I₂) = -(S₁ + S₂ - I) + ((S₁ - I₁) + (S₂ - I₂)) := by ring
    calc |I - (I₁ + I₂)|
        = |-(S₁ + S₂ - I) + ((S₁ - I₁) + (S₂ - I₂))| := by rw [hdecomp]
      _ ≤ |-(S₁ + S₂ - I)| + |(S₁ - I₁) + (S₂ - I₂)| := abs_add_le _ _
      _ ≤ |S₁ + S₂ - I| + (|S₁ - I₁| + |S₂ - I₂|) := by
          rw [abs_neg]
          gcongr
          exact abs_add_le _ _
      _ = |S₁ + S₂ - I| + |S₁ - I₁| + |S₂ - I₂| := by ring
  linarith

end WholeToSubintervalAdditivity

section RepairedLocalToGlobalAdditivity

/-- Splitting any tagged partition `P` of `[a, b]` at an interior point `c ∈ (a, b)`:
either `c` is already a node (splitting `P` cleanly with zero error), or `c` lies strictly inside
some subinterval `[xᵢ₀, xᵢ₀₊₁]` and inserting `c` yields sub-partitions `P₁, P₂` of mesh
`≤ P.mesh` whose Riemann–Stieltjes sums differ from `P` by the single term
`(f (t i₀) - f c) * (α (xᵢ₀₊₁) - α (xᵢ₀))`. -/
private theorem exists_split_partition_at {a c b : ℝ} (f α : ℝ → ℝ)
    (P : IntervalPartition a b) (t : Fin P.n → ℝ) (ht : P.IsTagFor t)
    (hac : a < c) (hcb : c < b) :
    (∃ (P₁ : IntervalPartition a c) (P₂ : IntervalPartition c b)
      (t₁ : Fin P₁.n → ℝ) (t₂ : Fin P₂.n → ℝ),
        P₁.mesh ≤ P.mesh ∧ P₂.mesh ≤ P.mesh ∧ P₁.IsTagFor t₁ ∧ P₂.IsTagFor t₂ ∧
        riemannStieltjesSum f α P t =
          riemannStieltjesSum f α P₁ t₁ + riemannStieltjesSum f α P₂ t₂) ∨
    (∃ (i₀ : Fin P.n) (P₁ : IntervalPartition a c) (P₂ : IntervalPartition c b)
      (t₁ : Fin P₁.n → ℝ) (t₂ : Fin P₂.n → ℝ),
        P.points i₀.castSucc < c ∧ c < P.points i₀.succ ∧
        P₁.mesh ≤ P.mesh ∧ P₂.mesh ≤ P.mesh ∧ P₁.IsTagFor t₁ ∧ P₂.IsTagFor t₂ ∧
        riemannStieltjesSum f α P t -
          (riemannStieltjesSum f α P₁ t₁ + riemannStieltjesSum f α P₂ t₂) =
          (f (t i₀) - f c) * (α (P.points i₀.succ) - α (P.points i₀.castSucc))) := by
  have ht' := (P.isTagFor_iff t).mp ht
  obtain ⟨k, hk_pos, hk_le, hk_prev, hk_ge⟩ := P.findFirstNodeGe hac hcb.le
  by_cases hkc : P.points ⟨k, by omega⟩ = c
  · -- Case 1: `c` is already the partition node `P.points k`.
    left
    have hk_lt_n : k < P.n := by
      by_contra hge
      have hkn : k = P.n := by omega
      have hlast : P.points ⟨k, by omega⟩ = b :=
        (P.points_congr (j := Fin.last P.n) (by simpa [Fin.last] using hkn)).trans P.right_eq
      linarith
    let P₁ : IntervalPartition a c := {
      n := k
      hn := hk_pos
      points j := P.points ⟨j.1, by omega⟩
      strictMono := fun i j hij ↦ P.strictMono (by exact hij)
      left_eq := P.left_eq
      right_eq := by simpa [Fin.last] using hkc
    }
    let P₂ : IntervalPartition c b := {
      n := P.n - k
      hn := by omega
      points j := P.points ⟨k + j.1, by omega⟩
      strictMono := fun i j hij ↦ P.strictMono (show (⟨k + i.1, by omega⟩ : Fin (P.n + 1)) <
        ⟨k + j.1, by omega⟩ by change k + i.1 < k + j.1; omega)
      left_eq := by simpa using hkc
      right_eq := (P.points_congr (j := Fin.last P.n) (by simp [Fin.last]; omega)).trans P.right_eq
    }
    let t₁ : Fin k → ℝ := fun i ↦ t ⟨i.1, by omega⟩
    let t₂ : Fin (P.n - k) → ℝ := fun j ↦ t ⟨k + j.1, by omega⟩
    have hm₁ : P₁.mesh ≤ P.mesh := by
      rw [IntervalPartition.mesh_le_iff]
      intro i
      have hi : i.1 < k := i.2
      exact P.subinterval_length_le_mesh ⟨i.1, by omega⟩
    have hm₂ : P₂.mesh ≤ P.mesh := by
      rw [IntervalPartition.mesh_le_iff]
      intro j
      have hj : j.1 < P.n - k := j.2
      have h1 : P₂.points j.castSucc = P.points (⟨k + j.1, by omega⟩ : Fin P.n).castSucc := rfl
      have h2 : P₂.points j.succ = P.points (⟨k + j.1, by omega⟩ : Fin P.n).succ :=
        P.points_congr (by simp [Fin.succ]; omega)
      rw [h1, h2]
      exact P.subinterval_length_le_mesh ⟨k + j.1, by omega⟩
    have ht₁ : P₁.IsTagFor t₁ := (P₁.isTagFor_iff t₁).mpr fun i ↦
      ht' ⟨i.1, by have hi := i.2; change i.1 < k at hi; omega⟩
    have ht₂ : P₂.IsTagFor t₂ := (P₂.isTagFor_iff t₂).mpr fun j ↦ by
      have hj : j.1 < P.n - k := j.2
      have h1 : P₂.points j.castSucc = P.points (⟨k + j.1, by omega⟩ : Fin P.n).castSucc := rfl
      have h2 : P₂.points j.succ = P.points (⟨k + j.1, by omega⟩ : Fin P.n).succ :=
        P.points_congr (by simp [Fin.succ]; omega)
      rw [h1, h2]
      exact ht' ⟨k + j.1, by omega⟩
    have hsum : riemannStieltjesSum f α P t =
        riemannStieltjesSum f α P₁ t₁ + riemannStieltjesSum f α P₂ t₂ := by
      let e : Fin (k + (P.n - k)) ≃ Fin P.n := finCongr (by omega)
      rw [riemannStieltjesSum_eq_sum, riemannStieltjesSum_eq_sum, riemannStieltjesSum_eq_sum,
        ← Equiv.sum_comp e, Fin.sum_univ_add]
      congr 1
    exact ⟨P₁, P₂, t₁, t₂, hm₁, hm₂, ht₁, ht₂, hsum⟩
  · -- Case 2: `P.points (k - 1) < c < P.points k`.
    right
    have hc_lt : c < P.points ⟨k, by omega⟩ := lt_of_le_of_ne hk_ge (Ne.symm hkc)
    let i₀ : Fin P.n := ⟨k - 1, by omega⟩
    have hi₀_left : P.points i₀.castSucc < c := hk_prev
    have hi₀_right : c < P.points i₀.succ := by
      have hfin : i₀.succ = ⟨k, by omega⟩ := by ext; simp [i₀, Fin.succ]; omega
      rwa [hfin]
    let P₁ : IntervalPartition a c := {
      n := k
      hn := hk_pos
      points j := if h : j.1 < k then P.points ⟨j.1, by omega⟩ else c
      strictMono := by
        intro i j hij
        dsimp only
        split_ifs with hi hj hj
        · exact P.strictMono (by exact hij)
        · have hle : P.points ⟨i.1, by omega⟩ ≤ P.points ⟨k - 1, by omega⟩ :=
            P.strictMono.monotone (show (⟨i.1, by omega⟩ : Fin (P.n + 1)) ≤
              ⟨k - 1, by omega⟩ by change i.1 ≤ k - 1; omega)
          exact lt_of_le_of_lt hle hk_prev
        · omega
        · have : i.1 = k := by omega
          have : j.1 = k := by omega
          omega
      left_eq := by
        simp only [Fin.val_zero, hk_pos, ↓reduceDIte]
        exact P.left_eq
      right_eq := by simp [Fin.last]
    }
    let P₂ : IntervalPartition c b := {
      n := P.n - k + 1
      hn := Nat.succ_pos _
      points j := if h : j.1 = 0 then c else P.points ⟨k - 1 + j.1, by omega⟩
      strictMono := by
        intro i j hij
        dsimp only
        split_ifs with hi hj hj
        · omega
        · have hle : P.points ⟨k, by omega⟩ ≤ P.points ⟨k - 1 + j.1, by omega⟩ :=
            P.strictMono.monotone (show (⟨k, by omega⟩ : Fin (P.n + 1)) ≤
              ⟨k - 1 + j.1, by omega⟩ by change k ≤ k - 1 + j.1; omega)
          exact lt_of_lt_of_le hc_lt hle
        · omega
        · exact P.strictMono (show (⟨k - 1 + i.1, by omega⟩ : Fin (P.n + 1)) <
            ⟨k - 1 + j.1, by omega⟩ by change k - 1 + i.1 < k - 1 + j.1; omega)
      left_eq := by simp
      right_eq := by
        have hne : P.n - k + 1 ≠ 0 := Nat.succ_ne_zero _
        simp only [Fin.val_last, hne, ↓reduceDIte]
        exact (P.points_congr (j := Fin.last P.n) (by simp [Fin.last]; omega)).trans P.right_eq
    }
    let t₁ : Fin k → ℝ := fun i ↦ if h : i.1 < k - 1 then t ⟨i.1, by omega⟩ else c
    let t₂ : Fin (P.n - k + 1) → ℝ := fun j ↦
      if h : j.1 = 0 then c else t ⟨k - 1 + j.1, by have hj := j.2; omega⟩
    have hm₁ : P₁.mesh ≤ P.mesh := by
      rw [IntervalPartition.mesh_le_iff]
      intro i
      have hi_lt : i.1 < k := i.2
      by_cases hi : i.1 < k - 1
      · have h1 : P₁.points i.castSucc = P.points (⟨i.1, by omega⟩ : Fin P.n).castSucc := by
          simp [P₁, Fin.castSucc, hi_lt]
        have h2 : P₁.points i.succ = P.points (⟨i.1, by omega⟩ : Fin P.n).succ := by
          simp [P₁, Fin.succ, show i.1 + 1 < k by omega]
        rw [h1, h2]
        exact P.subinterval_length_le_mesh ⟨i.1, by omega⟩
      · have hik : i.1 = k - 1 := by omega
        have h1 : P₁.points i.castSucc = P.points i₀.castSucc := by
          dsimp only [P₁]
          simp only [Fin.val_castSucc, hi_lt, ↓reduceDIte]
          exact P.points_congr hik
        have h2 : P₁.points i.succ = c := by
          simp [P₁, Fin.succ, show ¬ i.1 + 1 < k by omega]
        rw [h1, h2]
        calc c - P.points i₀.castSucc
            ≤ P.points i₀.succ - P.points i₀.castSucc := by linarith [hi₀_right]
          _ ≤ P.mesh := P.subinterval_length_le_mesh i₀
    have hm₂ : P₂.mesh ≤ P.mesh := by
      rw [IntervalPartition.mesh_le_iff]
      intro j
      have hj_lt : j.1 < P.n - k + 1 := j.2
      by_cases hj : j.1 = 0
      · have h1 : P₂.points j.castSucc = c := by simp [P₂, Fin.castSucc, hj]
        have h2 : P₂.points j.succ = P.points i₀.succ := by
          dsimp only [P₂]
          simp only [Fin.val_succ, show j.1 + 1 ≠ 0 by omega, ↓reduceDIte]
          exact P.points_congr (by simp [i₀, Fin.succ, hj])
        rw [h1, h2]
        calc P.points i₀.succ - c
            ≤ P.points i₀.succ - P.points i₀.castSucc := by linarith [hi₀_left]
          _ ≤ P.mesh := P.subinterval_length_le_mesh i₀
      · have h1 : P₂.points j.castSucc =
            P.points (⟨k - 1 + j.1, by omega⟩ : Fin P.n).castSucc := by
          simp [P₂, Fin.castSucc, hj]
        have h2 : P₂.points j.succ = P.points (⟨k - 1 + j.1, by omega⟩ : Fin P.n).succ := by
          dsimp only [P₂]
          simp only [Fin.val_succ, show j.1 + 1 ≠ 0 by omega, ↓reduceDIte]
          exact P.points_congr (by simp [Fin.succ]; omega)
        rw [h1, h2]
        exact P.subinterval_length_le_mesh ⟨k - 1 + j.1, by omega⟩
    have ht₁ : P₁.IsTagFor t₁ := (P₁.isTagFor_iff t₁).mpr fun i ↦ by
      have hi_lt : i.1 < k := i.2
      dsimp only [t₁]
      split_ifs with hi
      · have h1 : P₁.points i.castSucc = P.points (⟨i.1, by omega⟩ : Fin P.n).castSucc := by
          simp [P₁, Fin.castSucc, hi_lt]
        have h2 : P₁.points i.succ = P.points (⟨i.1, by omega⟩ : Fin P.n).succ := by
          simp [P₁, Fin.succ, show i.1 + 1 < k by omega]
        rw [h1, h2]
        exact ht' ⟨i.1, by omega⟩
      · have hik : i.1 = k - 1 := by omega
        have h1 : P₁.points i.castSucc = P.points i₀.castSucc := by
          dsimp only [P₁]
          simp only [Fin.val_castSucc, hi_lt, ↓reduceDIte]
          exact P.points_congr hik
        have h2 : P₁.points i.succ = c := by
          simp [P₁, Fin.succ, show ¬ i.1 + 1 < k by omega]
        rw [h1, h2]
        exact ⟨hi₀_left.le, le_rfl⟩
    have ht₂ : P₂.IsTagFor t₂ := (P₂.isTagFor_iff t₂).mpr fun j ↦ by
      have hj_lt : j.1 < P.n - k + 1 := j.2
      dsimp only [t₂]
      split_ifs with hj
      · have h1 : P₂.points j.castSucc = c := by simp [P₂, Fin.castSucc, hj]
        have h2 : P₂.points j.succ = P.points i₀.succ := by
          dsimp only [P₂]
          simp only [Fin.val_succ, show j.1 + 1 ≠ 0 by omega, ↓reduceDIte]
          exact P.points_congr (by simp [i₀, Fin.succ, hj])
        rw [h1, h2]
        exact ⟨le_rfl, hi₀_right.le⟩
      · have h1 : P₂.points j.castSucc =
            P.points (⟨k - 1 + j.1, by omega⟩ : Fin P.n).castSucc := by
          simp [P₂, Fin.castSucc, hj]
        have h2 : P₂.points j.succ = P.points (⟨k - 1 + j.1, by omega⟩ : Fin P.n).succ := by
          dsimp only [P₂]
          simp only [Fin.val_succ, show j.1 + 1 ≠ 0 by omega, ↓reduceDIte]
          exact P.points_congr (by simp [Fin.succ]; omega)
        rw [h1, h2]
        exact ht' ⟨k - 1 + j.1, by omega⟩
    have hsum_P₁ : riemannStieltjesSum f α P₁ t₁ =
        (∑ i : Fin (k - 1),
          f (t ⟨i.1, by omega⟩) *
            (α (P.points (⟨i.1, by omega⟩ : Fin P.n).succ) -
              α (P.points (⟨i.1, by omega⟩ : Fin P.n).castSucc))) +
          f c * (α c - α (P.points i₀.castSucc)) := by
      rw [riemannStieltjesSum_eq_sum]
      let e₁ : Fin ((k - 1) + 1) ≃ Fin k := finCongr (by omega)
      change (∑ i : Fin k, _) = _
      rw [← Equiv.sum_comp e₁, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have htag : t₁ (e₁ i.castSucc) = t ⟨i.1, by omega⟩ := by simp [t₁, e₁]
        have h1 : P₁.points (e₁ i.castSucc).castSucc =
            P.points (⟨i.1, by omega⟩ : Fin P.n).castSucc := by
          simp [P₁, e₁, Fin.castSucc, show i.1 < k by omega]
        have h2 : P₁.points (e₁ i.castSucc).succ = P.points (⟨i.1, by omega⟩ : Fin P.n).succ := by
          simp [P₁, e₁, Fin.succ, show i.1 + 1 < k by omega]
        rw [htag, h1, h2]
      · have hnot : ¬ (e₁ (Fin.last (k - 1))).1 < k - 1 := by simp [e₁]
        have htag : t₁ (e₁ (Fin.last (k - 1))) = c := by simp [t₁, hnot]
        have h1 : P₁.points (e₁ (Fin.last (k - 1))).castSucc = P.points i₀.castSucc := by
          dsimp only [P₁, e₁]
          simp only [Fin.val_castSucc, finCongr_apply, Fin.val_cast, Fin.val_last,
            show k - 1 < k by omega, ↓reduceDIte]
          rfl
        have h2 : P₁.points (e₁ (Fin.last (k - 1))).succ = c := by
          simp [P₁, e₁, Fin.succ, show ¬ k - 1 + 1 < k by omega]
        rw [htag, h1, h2]
    have hsum_P₂ : riemannStieltjesSum f α P₂ t₂ =
        f c * (α (P.points i₀.succ) - α c) +
        (∑ j : Fin (P.n - k),
          f (t ⟨k + j.1, by omega⟩) *
            (α (P.points (⟨k + j.1, by omega⟩ : Fin P.n).succ) -
              α (P.points (⟨k + j.1, by omega⟩ : Fin P.n).castSucc))) := by
      rw [riemannStieltjesSum_eq_sum]
      change (∑ j : Fin ((P.n - k) + 1), _) = _
      rw [Fin.sum_univ_succ]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (j.succ : Fin (P.n - k + 1)).1 ≠ 0 := by simp
      have htag : t₂ j.succ = t ⟨k + j.1, by omega⟩ := by
        dsimp only [t₂]
        simp only [hj, ↓reduceDIte]
        exact congrArg t (Fin.ext (by simp [Fin.succ]; omega))
      have h1 : P₂.points (j.succ : Fin (P.n - k + 1)).castSucc =
          P.points (⟨k + j.1, by omega⟩ : Fin P.n).castSucc := by
        dsimp only [P₂]
        simp only [Fin.val_castSucc, hj, ↓reduceDIte]
        exact P.points_congr (by simp [Fin.succ]; omega)
      have h2 : P₂.points (j.succ : Fin (P.n - k + 1)).succ =
          P.points (⟨k + j.1, by omega⟩ : Fin P.n).succ := by
        dsimp only [P₂]
        simp only [Fin.val_succ, show j.1 + 1 + 1 ≠ 0 by omega, ↓reduceDIte]
        exact P.points_congr (by simp [Fin.succ]; omega)
      rw [htag, h1, h2]
    have hsum_P : riemannStieltjesSum f α P t =
        (∑ i : Fin (k - 1),
          f (t ⟨i.1, by omega⟩) *
            (α (P.points (⟨i.1, by omega⟩ : Fin P.n).succ) -
              α (P.points (⟨i.1, by omega⟩ : Fin P.n).castSucc))) +
        f (t i₀) * (α (P.points i₀.succ) - α (P.points i₀.castSucc)) +
        (∑ j : Fin (P.n - k),
          f (t ⟨k + j.1, by omega⟩) *
            (α (P.points (⟨k + j.1, by omega⟩ : Fin P.n).succ) -
              α (P.points (⟨k + j.1, by omega⟩ : Fin P.n).castSucc))) := by
      rw [riemannStieltjesSum_eq_sum]
      let e : Fin (((k - 1) + 1) + (P.n - k)) ≃ Fin P.n := finCongr (by omega)
      rw [← Equiv.sum_comp e, Fin.sum_univ_add, Fin.sum_univ_castSucc]
      have hpart1 :
          (∑ i : Fin (k - 1),
            f (t (e (Fin.castAdd (P.n - k) i.castSucc))) *
              (α (P.points (e (Fin.castAdd (P.n - k) i.castSucc)).succ) -
                α (P.points (e (Fin.castAdd (P.n - k) i.castSucc)).castSucc))) =
          ∑ i : Fin (k - 1),
            f (t ⟨i.1, by omega⟩) *
              (α (P.points (⟨i.1, by omega⟩ : Fin P.n).succ) -
                α (P.points (⟨i.1, by omega⟩ : Fin P.n).castSucc)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hidx : e (Fin.castAdd (P.n - k) i.castSucc) = ⟨i.1, by omega⟩ := by ext; rfl
        rw [hidx]
      have hpart2 : e (Fin.castAdd (P.n - k) (Fin.last (k - 1))) = i₀ := by ext; rfl
      have hpart3 :
          (∑ j : Fin (P.n - k),
            f (t (e (Fin.natAdd ((k - 1) + 1) j))) *
              (α (P.points (e (Fin.natAdd ((k - 1) + 1) j)).succ) -
                α (P.points (e (Fin.natAdd ((k - 1) + 1) j)).castSucc))) =
          ∑ j : Fin (P.n - k),
            f (t ⟨k + j.1, by omega⟩) *
              (α (P.points (⟨k + j.1, by omega⟩ : Fin P.n).succ) -
                α (P.points (⟨k + j.1, by omega⟩ : Fin P.n).castSucc)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hidx : e (Fin.natAdd ((k - 1) + 1) j) = ⟨k + j.1, by omega⟩ := by
          ext; simp [e]; omega
        rw [hidx]
      rw [hpart1, hpart2, hpart3]
    refine ⟨i₀, P₁, P₂, t₁, t₂, hi₀_left, hi₀_right, hm₁, hm₂, ht₁, ht₂, ?_⟩
    rw [hsum_P, hsum_P₁, hsum_P₂]
    ring

/-- **Repaired local-to-global additivity (continuous integrand, monotone integrator)**
(`main.tex:322-326`): if `a < c < b`, `f` is continuous at `c`, `α` is monotone on `[a, b]`,
and `f` is Riemann–Stieltjes integrable on `[a, c]` and `[c, b]` with values `I₁` and `I₂`,
then `f` is Riemann–Stieltjes integrable on `[a, b]` with integral `I₁ + I₂`. -/
theorem hasRiemannStieltjesIntegral_join_of_continuousAt_integrand
    {f α : ℝ → ℝ} {a c b I₁ I₂ : ℝ}
    (hac : a < c) (hcb : c < b)
    (hf : ContinuousAt f c) (hα : MonotoneOn α (Icc a b))
    (h₁ : HasRiemannStieltjesIntegral f α a c I₁)
    (h₂ : HasRiemannStieltjesIntegral f α c b I₂) :
    HasRiemannStieltjesIntegral f α a b (I₁ + I₂) := by
  rw [hasRiemannStieltjesIntegral_iff]
  refine ⟨hac.trans hcb, fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hε₁⟩ := (hasRiemannStieltjesIntegral_iff.mp h₁).2 (ε / 3) (by positivity)
  obtain ⟨δ₂, hδ₂, hε₂⟩ := (hasRiemannStieltjesIntegral_iff.mp h₂).2 (ε / 3) (by positivity)
  have hvar_nonneg : 0 ≤ α b - α a := sub_nonneg.mpr
    (hα ⟨le_rfl, (hac.trans hcb).le⟩ ⟨(hac.trans hcb).le, le_rfl⟩ (hac.trans hcb).le)
  have hden_pos : 0 < α b - α a + 1 := by linarith
  obtain ⟨δ₃, hδ₃, hf_close⟩ :=
    Metric.continuousAt_iff.mp hf (ε / (3 * (α b - α a + 1))) (by positivity)
  let δ : ℝ := min δ₁ (min δ₂ δ₃)
  refine ⟨δ, lt_min hδ₁ (lt_min hδ₂ hδ₃), fun P t hmesh ht ↦ ?_⟩
  have hδ_le₁ : δ ≤ δ₁ := min_le_left _ _
  have hδ_le₂ : δ ≤ δ₂ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le₃ : δ ≤ δ₃ := le_trans (min_le_right _ _) (min_le_right _ _)
  rcases exists_split_partition_at f α P t ht hac hcb with
    ⟨P₁, P₂, t₁, t₂, hm₁, hm₂, ht₁, ht₂, hsum⟩ |
    ⟨i₀, P₁, P₂, t₁, t₂, hleft, hright, hm₁, hm₂, ht₁, ht₂, hdiff⟩
  · have e1 := hε₁ P₁ t₁ (lt_of_le_of_lt hm₁ (lt_of_lt_of_le hmesh hδ_le₁)) ht₁
    have e2 := hε₂ P₂ t₂ (lt_of_le_of_lt hm₂ (lt_of_lt_of_le hmesh hδ_le₂)) ht₂
    rw [hsum]
    have hsplit : riemannStieltjesSum f α P₁ t₁ + riemannStieltjesSum f α P₂ t₂ - (I₁ + I₂) =
        (riemannStieltjesSum f α P₁ t₁ - I₁) + (riemannStieltjesSum f α P₂ t₂ - I₂) := by ring
    rw [hsplit]
    linarith [abs_add_le (riemannStieltjesSum f α P₁ t₁ - I₁)
      (riemannStieltjesSum f α P₂ t₂ - I₂)]
  · have e1 := hε₁ P₁ t₁ (lt_of_le_of_lt hm₁ (lt_of_lt_of_le hmesh hδ_le₁)) ht₁
    have e2 := hε₂ P₂ t₂ (lt_of_le_of_lt hm₂ (lt_of_lt_of_le hmesh hδ_le₂)) ht₂
    have ht_i₀ := (P.isTagFor_iff t).mp ht i₀
    have hdist : dist (t i₀) c < δ₃ := by
      rw [Real.dist_eq, abs_lt]
      have hlen : P.points i₀.succ - P.points i₀.castSucc < δ₃ :=
        lt_of_le_of_lt (P.subinterval_length_le_mesh i₀) (lt_of_lt_of_le hmesh hδ_le₃)
      constructor <;> linarith [ht_i₀.1, ht_i₀.2, hleft, hright]
    have hf_err : |f (t i₀) - f c| < ε / (3 * (α b - α a + 1)) := by
      simpa [Real.dist_eq] using hf_close hdist
    have hα_err : |α (P.points i₀.succ) - α (P.points i₀.castSucc)| ≤ α b - α a := by
      have hm_sub : α (P.points i₀.castSucc) ≤ α (P.points i₀.succ) :=
        hα (P.points_mem_Icc i₀.castSucc) (P.points_mem_Icc i₀.succ) (P.subinterval_lt i₀).le
      have ha_lo : α a ≤ α (P.points i₀.castSucc) :=
        hα ⟨le_rfl, (hac.trans hcb).le⟩ (P.points_mem_Icc i₀.castSucc)
          (P.points_mem_Icc i₀.castSucc).1
      have hb_hi : α (P.points i₀.succ) ≤ α b :=
        hα (P.points_mem_Icc i₀.succ) ⟨(hac.trans hcb).le, le_rfl⟩
          (P.points_mem_Icc i₀.succ).2
      rw [abs_of_nonneg (sub_nonneg.mpr hm_sub)]
      linarith
    have hterm :
        |(f (t i₀) - f c) * (α (P.points i₀.succ) - α (P.points i₀.castSucc))| < ε / 3 := by
      rw [abs_mul]
      calc |f (t i₀) - f c| * |α (P.points i₀.succ) - α (P.points i₀.castSucc)|
          ≤ |f (t i₀) - f c| * (α b - α a) :=
            mul_le_mul_of_nonneg_left hα_err (abs_nonneg _)
        _ ≤ (ε / (3 * (α b - α a + 1))) * (α b - α a) :=
            mul_le_mul_of_nonneg_right hf_err.le hvar_nonneg
        _ < ε / 3 := by
            have h3den : 0 < 3 * (α b - α a + 1) := by positivity
            rw [div_mul_eq_mul_div, div_lt_div_iff₀ h3den (by norm_num : (0 : ℝ) < 3)]
            nlinarith
    have hdecomp : riemannStieltjesSum f α P t - (I₁ + I₂) =
        (f (t i₀) - f c) * (α (P.points i₀.succ) - α (P.points i₀.castSucc)) +
        ((riemannStieltjesSum f α P₁ t₁ - I₁) + (riemannStieltjesSum f α P₂ t₂ - I₂)) := by
      linarith [hdiff]
    rw [hdecomp]
    have htri1 := abs_add_le
      ((f (t i₀) - f c) * (α (P.points i₀.succ) - α (P.points i₀.castSucc)))
      ((riemannStieltjesSum f α P₁ t₁ - I₁) + (riemannStieltjesSum f α P₂ t₂ - I₂))
    have htri2 := abs_add_le
      (riemannStieltjesSum f α P₁ t₁ - I₁) (riemannStieltjesSum f α P₂ t₂ - I₂)
    linarith

/-- **Repaired local-to-global additivity (continuous integrator, bounded integrand)**
(`main.tex:322-326`): if `a < c < b`, `α` is continuous at `c`, `f` is bounded on `[a, b]`, and
`f` is Riemann–Stieltjes integrable on `[a, c]` and `[c, b]` with values `I₁` and `I₂`, then
`f` is Riemann–Stieltjes integrable on `[a, b]` with integral `I₁ + I₂`. -/
theorem hasRiemannStieltjesIntegral_join_of_continuousAt_integrator
    {f α : ℝ → ℝ} {a c b I₁ I₂ M : ℝ}
    (hac : a < c) (hcb : c < b)
    (hα : ContinuousAt α c) (hM : 0 ≤ M) (hf_bdd : ∀ x ∈ Icc a b, |f x| ≤ M)
    (h₁ : HasRiemannStieltjesIntegral f α a c I₁)
    (h₂ : HasRiemannStieltjesIntegral f α c b I₂) :
    HasRiemannStieltjesIntegral f α a b (I₁ + I₂) := by
  rw [hasRiemannStieltjesIntegral_iff]
  refine ⟨hac.trans hcb, fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hε₁⟩ := (hasRiemannStieltjesIntegral_iff.mp h₁).2 (ε / 3) (by positivity)
  obtain ⟨δ₂, hδ₂, hε₂⟩ := (hasRiemannStieltjesIntegral_iff.mp h₂).2 (ε / 3) (by positivity)
  obtain ⟨δ₃, hδ₃, hα_close⟩ :=
    Metric.continuousAt_iff.mp hα (ε / (12 * (M + 1))) (by positivity)
  let δ : ℝ := min δ₁ (min δ₂ δ₃)
  refine ⟨δ, lt_min hδ₁ (lt_min hδ₂ hδ₃), fun P t hmesh ht ↦ ?_⟩
  have hδ_le₁ : δ ≤ δ₁ := min_le_left _ _
  have hδ_le₂ : δ ≤ δ₂ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le₃ : δ ≤ δ₃ := le_trans (min_le_right _ _) (min_le_right _ _)
  rcases exists_split_partition_at f α P t ht hac hcb with
    ⟨P₁, P₂, t₁, t₂, hm₁, hm₂, ht₁, ht₂, hsum⟩ |
    ⟨i₀, P₁, P₂, t₁, t₂, hleft, hright, hm₁, hm₂, ht₁, ht₂, hdiff⟩
  · have e1 := hε₁ P₁ t₁ (lt_of_le_of_lt hm₁ (lt_of_lt_of_le hmesh hδ_le₁)) ht₁
    have e2 := hε₂ P₂ t₂ (lt_of_le_of_lt hm₂ (lt_of_lt_of_le hmesh hδ_le₂)) ht₂
    rw [hsum]
    have hsplit : riemannStieltjesSum f α P₁ t₁ + riemannStieltjesSum f α P₂ t₂ - (I₁ + I₂) =
        (riemannStieltjesSum f α P₁ t₁ - I₁) + (riemannStieltjesSum f α P₂ t₂ - I₂) := by ring
    rw [hsplit]
    linarith [abs_add_le (riemannStieltjesSum f α P₁ t₁ - I₁)
      (riemannStieltjesSum f α P₂ t₂ - I₂)]
  · have e1 := hε₁ P₁ t₁ (lt_of_le_of_lt hm₁ (lt_of_lt_of_le hmesh hδ_le₁)) ht₁
    have e2 := hε₂ P₂ t₂ (lt_of_le_of_lt hm₂ (lt_of_lt_of_le hmesh hδ_le₂)) ht₂
    have ht_i₀ := (P.isTagFor_iff t).mp ht i₀
    have hlen : P.points i₀.succ - P.points i₀.castSucc < δ₃ :=
      lt_of_le_of_lt (P.subinterval_length_le_mesh i₀) (lt_of_lt_of_le hmesh hδ_le₃)
    have hd1 : dist (P.points i₀.castSucc) c < δ₃ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hd2 : dist (P.points i₀.succ) c < δ₃ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hα_err : |α (P.points i₀.succ) - α (P.points i₀.castSucc)| < ε / (6 * (M + 1)) := by
      have h1 : |α (P.points i₀.castSucc) - α c| < ε / (12 * (M + 1)) := by
        simpa [Real.dist_eq] using hα_close hd1
      have h2 : |α (P.points i₀.succ) - α c| < ε / (12 * (M + 1)) := by
        simpa [Real.dist_eq] using hα_close hd2
      have hsub : α (P.points i₀.succ) - α (P.points i₀.castSucc) =
          (α (P.points i₀.succ) - α c) - (α (P.points i₀.castSucc) - α c) := by ring
      have hhalf : ε / (12 * (M + 1)) + ε / (12 * (M + 1)) = ε / (6 * (M + 1)) := by
        have hM1 : M + 1 ≠ 0 := by linarith
        field_simp [hM1]
        ring
      calc |α (P.points i₀.succ) - α (P.points i₀.castSucc)|
          ≤ |α (P.points i₀.succ) - α c| + |α (P.points i₀.castSucc) - α c| := by
              rw [hsub]; exact abs_sub _ _
        _ < ε / (12 * (M + 1)) + ε / (12 * (M + 1)) := add_lt_add h2 h1
        _ = ε / (6 * (M + 1)) := hhalf
    have ht_mem : t i₀ ∈ Icc a b :=
      ⟨(P.points_mem_Icc i₀.castSucc).1.trans ht_i₀.1,
        ht_i₀.2.trans (P.points_mem_Icc i₀.succ).2⟩
    have hf_err : |f (t i₀) - f c| ≤ 2 * M := by
      calc |f (t i₀) - f c|
          ≤ |f (t i₀)| + |f c| := abs_sub _ _
        _ ≤ M + M := add_le_add (hf_bdd (t i₀) ht_mem) (hf_bdd c ⟨hac.le, hcb.le⟩)
        _ = 2 * M := by ring
    have hterm :
        |(f (t i₀) - f c) * (α (P.points i₀.succ) - α (P.points i₀.castSucc))| < ε / 3 := by
      rw [abs_mul]
      calc |f (t i₀) - f c| * |α (P.points i₀.succ) - α (P.points i₀.castSucc)|
          ≤ (2 * M) * (ε / (6 * (M + 1))) :=
            mul_le_mul hf_err hα_err.le (abs_nonneg _) (by linarith)
        _ < ε / 3 := by
            have h6M : 0 < 6 * (M + 1) := by positivity
            rw [mul_div_assoc', div_lt_div_iff₀ h6M (by norm_num : (0 : ℝ) < 3)]
            nlinarith
    have hdecomp : riemannStieltjesSum f α P t - (I₁ + I₂) =
        (f (t i₀) - f c) * (α (P.points i₀.succ) - α (P.points i₀.castSucc)) +
        ((riemannStieltjesSum f α P₁ t₁ - I₁) + (riemannStieltjesSum f α P₂ t₂ - I₂)) := by
      linarith [hdiff]
    rw [hdecomp]
    have htri1 := abs_add_le
      ((f (t i₀) - f c) * (α (P.points i₀.succ) - α (P.points i₀.castSucc)))
      ((riemannStieltjesSum f α P₁ t₁ - I₁) + (riemannStieltjesSum f α P₂ t₂ - I₂))
    have htri2 := abs_add_le
      (riemannStieltjesSum f α P₁ t₁ - I₁) (riemannStieltjesSum f α P₂ t₂ - I₂)
    linarith

end RepairedLocalToGlobalAdditivity

end Papers.arxiv_2607_27298
