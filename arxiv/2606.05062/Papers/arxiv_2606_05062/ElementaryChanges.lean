module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaume Llabrés, Maxi San Miguel, Raúl Toral,
   "Partisan voter model on complex networks: Dynamics of local ordering", arXiv:2606.05062
   (v2), https://arxiv.org/abs/2606.05062, DOI: https://doi.org/10.1016/j.chaos.2026.118987.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05062.ReducedPA

/-!
# Partisan Voter Model on Complex Networks: Elementary Flip Variations and Link Probabilities

Formalizes Table 1 and Equations (A1)–(A5) of Appendix A of Jaume Llabrés, Maxi San Miguel,
and Raúl Toral, *Partisan voter model on complex networks: Dynamics of local ordering*
(`arXiv:2606.05062v2`):

1. **Elementary single-vertex flip variations (`Table 1`)**: Exact graph-theoretic variation
   `δX = X(flipAt s v) - X(s)` for `X ∈ {Δ, Σ, ρ^+, ρ^-, ρ^s, ρ^u, ρ}` under a single-vertex
   opinion flip `s_v ↦ -s_v` on an arbitrary finite simple graph `G`.
2. **Conditional neighbor probabilities (`Eqs. (27)–(31)`)**: Active and inert conditional
   link probabilities `P(s', p' | s, p)`, normalization `∑_{s', p'} P(s', p' | s, p) = 1`, and the
   exact `1 ± 2Δ` group denominators.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_05062

open Finset

section ElementaryChanges

variable {V : Type*} [Fintype V]

/-- Number `n_σ^π` of neighbors of `v` in `G` with state `σ` and preference `π` (`Table 1`). -/
@[expose] noncomputable def nbrClassCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (s p : V → Spin) (v : V) (σ π : Spin) : ℕ :=
  #{j ∈ G.neighborFinset v | s j = σ ∧ p j = π}

/-- Partition of a vertex's degree into the four `(state, preference)` neighbor classes
(`main_v3_arXiv.tex`, Eq. (16)). -/
theorem sum_nbrClassCount_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (s p : V → Spin) (v : V) :
    nbrClassCount G s p v .plus .plus + nbrClassCount G s p v .minus .plus +
      nbrClassCount G s p v .plus .minus + nbrClassCount G s p v .minus .minus = G.degree v := by
  simp only [nbrClassCount, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ j ∈ G.neighborFinset v,
      (if s j = .plus ∧ p j = .plus then 1 else 0) +
      (if s j = .minus ∧ p j = .plus then 1 else 0) +
      (if s j = .plus ∧ p j = .minus then 1 else 0) +
      (if s j = .minus ∧ p j = .minus then 1 else 0) = 1 := by
    intro j _
    cases s j <;> cases p j <;> decide
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
    SimpleGraph.card_neighborFinset_eq_degree]

variable [DecidableEq V]

/-- Flipping the opinion state of a single vertex `v : V` (`s_v ↦ -s_v`). -/
@[expose] def flipAt (s : V → Spin) (v : V) : V → Spin :=
  Function.update s v (s v).neg

private theorem classCount_flipAt_real (s p : V → Spin) (v : V) (σ π : Spin) :
    (classCount (flipAt s v) p σ π : ℝ) - (classCount s p σ π : ℝ) =
      (if (s v).neg = σ ∧ p v = π then 1 else 0) -
      (if s v = σ ∧ p v = π then 1 else 0) := by
  classical
  simp only [classCount_def, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single v]
  · simp [flipAt]
  · intro i _ hiv
    simp [flipAt, Function.update_of_ne hiv]
  · intro hv
    exact (hv (Finset.mem_univ v)).elim

/-- Elementary variation `δΔ = -s_v / N` under a single-vertex flip `s_v ↦ -s_v` (`Table 1`). -/
theorem imbalance_flipAt (s p : V → Spin) (v : V) :
    imbalance (flipAt s v) p - imbalance s p = -(s v).toReal / (Fintype.card V : ℝ) := by
  simp only [imbalance_def, classDensity_def, ← sub_div]
  have h1 := classCount_flipAt_real s p v .plus .plus
  have h2 := classCount_flipAt_real s p v .minus .minus
  have hnum :
      ((classCount (flipAt s v) p .plus .plus : ℝ) -
        (classCount (flipAt s v) p .minus .minus : ℝ)) -
        ((classCount s p .plus .plus : ℝ) - (classCount s p .minus .minus : ℝ)) =
      -(s v).toReal := by
    cases hs : s v <;> cases hp : p v <;>
      simp only [hs, hp, Spin.toReal_plus, Spin.toReal_minus, Spin.neg_plus, Spin.neg_minus,
        reduceCtorEq, and_self, and_false, false_and, ↓reduceIte] at h1 h2 ⊢ <;>
      linarith
  rw [hnum]

/-- Elementary variation `δΣ = -s_v p_v / N` under a single-vertex flip `s_v ↦ -s_v`
(`Table 1`). -/
theorem satisfiedDensity_flipAt (s p : V → Spin) (v : V) :
    satisfiedDensity (flipAt s v) p - satisfiedDensity s p =
      -(s v).toReal * (p v).toReal / (Fintype.card V : ℝ) := by
  simp only [satisfiedDensity_def, classDensity_def, ← add_div, ← sub_div]
  have h1 := classCount_flipAt_real s p v .plus .plus
  have h2 := classCount_flipAt_real s p v .minus .minus
  have hnum :
      ((classCount (flipAt s v) p .plus .plus : ℝ) +
        (classCount (flipAt s v) p .minus .minus : ℝ)) -
        ((classCount s p .plus .plus : ℝ) + (classCount s p .minus .minus : ℝ)) =
      -(s v).toReal * (p v).toReal := by
    cases hs : s v <;> cases hp : p v <;>
      simp only [hs, hp, Spin.toReal_plus, Spin.toReal_minus, Spin.neg_plus, Spin.neg_minus,
        reduceCtorEq, and_self, and_false, false_and, ↓reduceIte] at h1 h2 ⊢ <;>
      linarith
  rw [hnum]

private theorem flipAt_symm_neighbor_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → Spin → Spin → ℝ) (hw : ∀ i j σ τ, w i j σ τ = w j i τ σ)
    (s : V → Spin) (v : V) :
    (∑ i : V, ∑ j ∈ G.neighborFinset i, w i j (flipAt s v i) (flipAt s v j)) -
      (∑ i : V, ∑ j ∈ G.neighborFinset i, w i j (s i) (s j)) =
    2 * ∑ j ∈ G.neighborFinset v, (w v j (s v).neg (s j) - w v j (s v) (s j)) := by
  simp only [← Finset.sum_sub_distrib]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
  have hv_term :
      (∑ j ∈ G.neighborFinset v,
        (w v j (flipAt s v v) (flipAt s v j) - w v j (s v) (s j))) =
      ∑ j ∈ G.neighborFinset v, (w v j (s v).neg (s j) - w v j (s v) (s j)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjv : j ≠ v := (G.ne_of_adj ((G.mem_neighborFinset v j).mp hj)).symm
    simp [flipAt, hjv]
  have herase_term :
      (∑ i ∈ Finset.univ.erase v, ∑ j ∈ G.neighborFinset i,
        (w i j (flipAt s v i) (flipAt s v j) - w i j (s i) (s j))) =
      ∑ j ∈ G.neighborFinset v, (w v j (s v).neg (s j) - w v j (s v) (s j)) := by
    have hinner : ∀ i ∈ Finset.univ.erase v,
        (∑ j ∈ G.neighborFinset i,
          (w i j (flipAt s v i) (flipAt s v j) - w i j (s i) (s j))) =
        if v ∈ G.neighborFinset i then
          w v i (s v).neg (s i) - w v i (s v) (s i)
        else 0 := by
      intro i hi
      have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
      by_cases hvi : v ∈ G.neighborFinset i
      · simp only [hvi, ↓reduceIte]
        rw [Finset.sum_eq_single v]
        · simp [flipAt, hiv, hw i v]
        · intro j _ hjv
          simp [flipAt, hiv, hjv]
        · intro hv
          exact (hv hvi).elim
      · simp only [hvi, ↓reduceIte]
        rw [Finset.sum_eq_zero]
        intro j hj
        have hjv : j ≠ v := fun h ↦ hvi (h ▸ hj)
        simp [flipAt, hiv, hjv]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hfilt : (Finset.univ.erase v).filter (fun i ↦ v ∈ G.neighborFinset i) =
        G.neighborFinset v := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        SimpleGraph.mem_neighborFinset]
      exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨(G.ne_of_adj h).symm, h.symm⟩⟩
    rw [hfilt]
  rw [hv_term, herase_term]
  ring

private theorem sum_neighbor_spin_pair {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (s p : W → Spin) (v : W) (g : Spin → Spin → ℝ) :
    (∑ j ∈ G.neighborFinset v, g (s j) (p j)) =
      (nbrClassCount G s p v .plus .plus : ℝ) * g .plus .plus +
      (nbrClassCount G s p v .minus .plus : ℝ) * g .minus .plus +
      (nbrClassCount G s p v .plus .minus : ℝ) * g .plus .minus +
      (nbrClassCount G s p v .minus .minus : ℝ) * g .minus .minus := by
  have hsplit : ∀ j ∈ G.neighborFinset v,
      g (s j) (p j) =
        (if s j = .plus ∧ p j = .plus then g .plus .plus else 0) +
        (if s j = .minus ∧ p j = .plus then g .minus .plus else 0) +
        (if s j = .plus ∧ p j = .minus then g .plus .minus else 0) +
        (if s j = .minus ∧ p j = .minus then g .minus .minus else 0) := by
    intro j _
    cases s j <;> cases p j <;> simp
  rw [Finset.sum_congr rfl hsplit]
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    nbrClassCount]

/-- Elementary variation `δρ^+` under a single-vertex flip `s_v ↦ -s_v` (`Table 1`, col. 4). -/
theorem activeDensityPlus_flipAt (G : SimpleGraph V) [DecidableRel G.Adj]
    (s p : V → Spin) (v : V) :
    activeDensityPlus G (flipAt s v) p - activeDensityPlus G s p =
      (s v).toReal * ((1 + (p v).toReal) / 2) *
        ((nbrClassCount G s p v .plus .plus : ℝ) - (nbrClassCount G s p v .minus .plus : ℝ)) /
        (totalLinks G : ℝ) := by
  simp only [activeDensityPlus_def, ← sub_div]
  rw [flipAt_symm_neighbor_sum G
    (fun i j σ τ ↦ (1 - σ.toReal * τ.toReal) * (1 + (p i).toReal) * (1 + (p j).toReal))
    (fun i j σ τ ↦ by ring)]
  rw [sum_neighbor_spin_pair G s p v
    (fun σ τ ↦
      (1 - (s v).neg.toReal * σ.toReal) * (1 + (p v).toReal) * (1 + τ.toReal) -
      (1 - (s v).toReal * σ.toReal) * (1 + (p v).toReal) * (1 + τ.toReal))]
  cases s v <;> cases p v <;>
    simp only [Spin.toReal_plus, Spin.toReal_minus, Spin.neg_plus, Spin.neg_minus] <;>
    ring

/-- Elementary variation `δρ^-` under a single-vertex flip `s_v ↦ -s_v` (`Table 1`, col. 5). -/
theorem activeDensityMinus_flipAt (G : SimpleGraph V) [DecidableRel G.Adj]
    (s p : V → Spin) (v : V) :
    activeDensityMinus G (flipAt s v) p - activeDensityMinus G s p =
      (s v).toReal * ((1 - (p v).toReal) / 2) *
        ((nbrClassCount G s p v .plus .minus : ℝ) - (nbrClassCount G s p v .minus .minus : ℝ)) /
        (totalLinks G : ℝ) := by
  simp only [activeDensityMinus_def, ← sub_div]
  rw [flipAt_symm_neighbor_sum G
    (fun i j σ τ ↦ (1 - σ.toReal * τ.toReal) * (1 - (p i).toReal) * (1 - (p j).toReal))
    (fun i j σ τ ↦ by ring)]
  rw [sum_neighbor_spin_pair G s p v
    (fun σ τ ↦
      (1 - (s v).neg.toReal * σ.toReal) * (1 - (p v).toReal) * (1 - τ.toReal) -
      (1 - (s v).toReal * σ.toReal) * (1 - (p v).toReal) * (1 - τ.toReal))]
  cases s v <;> cases p v <;>
    simp only [Spin.toReal_plus, Spin.toReal_minus, Spin.neg_plus, Spin.neg_minus] <;>
    ring

/-- Elementary variation `δρ^s` under a single-vertex flip `s_v ↦ -s_v` (`Table 1`, col. 6). -/
theorem activeDensitySat_flipAt (G : SimpleGraph V) [DecidableRel G.Adj]
    (s p : V → Spin) (v : V) :
    activeDensitySat G (flipAt s v) p - activeDensitySat G s p =
      -(s v).toReal * (p v).toReal *
        (if p v = .plus then (nbrClassCount G s p v .minus .minus : ℝ)
         else (nbrClassCount G s p v .plus .plus : ℝ)) /
        (totalLinks G : ℝ) := by
  simp only [activeDensitySat_def, ← sub_div]
  rw [flipAt_symm_neighbor_sum G
    (fun i j σ τ ↦
      (1 - σ.toReal * τ.toReal) * (1 + σ.toReal * (p i).toReal) * (1 + τ.toReal * (p j).toReal))
    (fun i j σ τ ↦ by ring)]
  rw [sum_neighbor_spin_pair G s p v
    (fun σ τ ↦
      (1 - (s v).neg.toReal * σ.toReal) * (1 + (s v).neg.toReal * (p v).toReal) *
        (1 + σ.toReal * τ.toReal) -
      (1 - (s v).toReal * σ.toReal) * (1 + (s v).toReal * (p v).toReal) *
        (1 + σ.toReal * τ.toReal))]
  cases s v <;> cases p v <;>
    simp only [Spin.toReal_plus, Spin.toReal_minus, Spin.neg_plus, Spin.neg_minus,
      reduceCtorEq, ↓reduceIte] <;>
    ring

/-- Elementary variation `δρ^u` under a single-vertex flip `s_v ↦ -s_v` (`Table 1`, col. 7). -/
theorem activeDensityUnsat_flipAt (G : SimpleGraph V) [DecidableRel G.Adj]
    (s p : V → Spin) (v : V) :
    activeDensityUnsat G (flipAt s v) p - activeDensityUnsat G s p =
      (s v).toReal * (p v).toReal *
        (if p v = .plus then (nbrClassCount G s p v .plus .minus : ℝ)
         else (nbrClassCount G s p v .minus .plus : ℝ)) /
        (totalLinks G : ℝ) := by
  simp only [activeDensityUnsat_def, ← sub_div]
  rw [flipAt_symm_neighbor_sum G
    (fun i j σ τ ↦
      (1 - σ.toReal * τ.toReal) * (1 - σ.toReal * (p i).toReal) * (1 - τ.toReal * (p j).toReal))
    (fun i j σ τ ↦ by ring)]
  rw [sum_neighbor_spin_pair G s p v
    (fun σ τ ↦
      (1 - (s v).neg.toReal * σ.toReal) * (1 - (s v).neg.toReal * (p v).toReal) *
        (1 - σ.toReal * τ.toReal) -
      (1 - (s v).toReal * σ.toReal) * (1 - (s v).toReal * (p v).toReal) *
        (1 - σ.toReal * τ.toReal))]
  cases s v <;> cases p v <;>
    simp only [Spin.toReal_plus, Spin.toReal_minus, Spin.neg_plus, Spin.neg_minus,
      reduceCtorEq, ↓reduceIte] <;>
    ring

/-- Elementary variation `δρ = (n_s^+ + n_s^- - n_{-s}^+ - n_{-s}^-) / E` under a single-vertex
flip `s_v ↦ -s_v` (`Table 1`, col. 8). -/
theorem activeDensity_flipAt (G : SimpleGraph V) [DecidableRel G.Adj]
    (s p : V → Spin) (v : V) :
    activeDensity G (flipAt s v) - activeDensity G s =
      (s v).toReal *
        ((nbrClassCount G s p v .plus .plus : ℝ) + (nbrClassCount G s p v .plus .minus : ℝ) -
         (nbrClassCount G s p v .minus .plus : ℝ) - (nbrClassCount G s p v .minus .minus : ℝ)) /
        (totalLinks G : ℝ) := by
  rw [activeDensity_eq_sum G (flipAt s v) p, activeDensity_eq_sum G s p]
  have hsum :
      (activeDensityPlus G (flipAt s v) p + activeDensityMinus G (flipAt s v) p +
        activeDensitySat G (flipAt s v) p + activeDensityUnsat G (flipAt s v) p) -
      (activeDensityPlus G s p + activeDensityMinus G s p +
        activeDensitySat G s p + activeDensityUnsat G s p) =
      (activeDensityPlus G (flipAt s v) p - activeDensityPlus G s p) +
      (activeDensityMinus G (flipAt s v) p - activeDensityMinus G s p) +
      (activeDensitySat G (flipAt s v) p - activeDensitySat G s p) +
      (activeDensityUnsat G (flipAt s v) p - activeDensityUnsat G s p) := by ring
  rw [hsum, activeDensityPlus_flipAt, activeDensityMinus_flipAt,
    activeDensitySat_flipAt, activeDensityUnsat_flipAt]
  cases s v <;> cases p v <;>
    simp only [Spin.toReal_plus, Spin.toReal_minus, reduceCtorEq, ↓reduceIte] <;>
    ring

end ElementaryChanges

section ConditionalProbabilities

/-- Conditional probability `P(s', p' | s, p)` that a neighbor of a node of class `(s, p)` has
state `s'` and preference `p'` (`main_v3_arXiv.tex`, Appendix A, Eqs. (A1)–(A5)). -/
@[expose] noncomputable def condLinkProb (Δ S rp rm rs ru : ℝ) (s p s' p' : Spin) : ℝ :=
  if s' = s then
    let pact :=
      match s, p with
      | .plus, .plus => (rp + rs) / (S + Δ)
      | .minus, .plus => (rp + ru) / (1 - S - Δ)
      | .plus, .minus => (rm + ru) / (1 - S + Δ)
      | .minus, .minus => (rm + rs) / (S - Δ)
    (1 - pact) * (stateClassDensity Δ S s p' /
      (stateClassDensity Δ S s .plus + stateClassDensity Δ S s .minus))
  else
    match s, p, p' with
    | .plus, .plus, .plus => rp / (S + Δ)
    | .plus, .plus, .minus => rs / (S + Δ)
    | .minus, .plus, .plus => rp / (1 - S - Δ)
    | .minus, .plus, .minus => ru / (1 - S - Δ)
    | .plus, .minus, .plus => ru / (1 - S + Δ)
    | .plus, .minus, .minus => rm / (1 - S + Δ)
    | .minus, .minus, .plus => rs / (S - Δ)
    | .minus, .minus, .minus => rm / (S - Δ)

/-- Normalization `∑_{s', p'} P(s', p' | s, p) = 1` of conditional link probabilities whenever
the conditioning class density `x_s^p` and group density `x_s` are nonzero
(`main_v3_arXiv.tex`, Eq. (A2)). -/
theorem sum_condLinkProb_eq_one {Δ S : ℝ} (h1p : 1 + 2 * Δ ≠ 0) (h1m : 1 - 2 * Δ ≠ 0)
    (rp rm rs ru : ℝ) {s p : Spin} (hsd : stateClassDensity Δ S s p ≠ 0) :
    ∑ s' : Spin, ∑ p' : Spin, condLinkProb Δ S rp rm rs ru s p s' p' = 1 := by
  have h1p' : 1 + Δ * 2 ≠ 0 := by intro h; apply h1p; linarith
  have h1m' : 1 - Δ * 2 ≠ 0 := by intro h; apply h1m; linarith
  cases s <;> cases p
  · rw [stateClassDensity_plus_plus] at hsd
    have hden : S + Δ ≠ 0 := by intro h; apply hsd; rw [h]; ring
    dsimp only [condLinkProb]
    simp only [Spin.sum_univ, reduceCtorEq, ↓reduceIte,
      stateClassDensity_plus_plus, stateClassDensity_plus_minus]
    field_simp [hden]
    set invp := (1 + Δ * 2)⁻¹
    have hp : (1 + Δ * 2) * invp = 1 := mul_inv_cancel₀ h1p'
    calc _ = (S + Δ - rp - rs) * ((1 + Δ * 2) * invp) + rp + rs := by ring
      _ = S + Δ := by rw [hp]; ring
  · rw [stateClassDensity_plus_minus] at hsd
    have hden : 1 - S + Δ ≠ 0 := by intro h; apply hsd; rw [h]; ring
    dsimp only [condLinkProb]
    simp only [Spin.sum_univ, reduceCtorEq, ↓reduceIte,
      stateClassDensity_plus_plus, stateClassDensity_plus_minus]
    field_simp [hden]
    set invp := (1 + Δ * 2)⁻¹
    have hp : (1 + Δ * 2) * invp = 1 := mul_inv_cancel₀ h1p'
    calc _ = (1 - S + Δ - rm - ru) * ((1 + Δ * 2) * invp) + rm + ru := by ring
      _ = 1 - S + Δ := by rw [hp]; ring
  · rw [stateClassDensity_minus_plus] at hsd
    have hden : 1 - S - Δ ≠ 0 := by intro h; apply hsd; rw [h]; ring
    dsimp only [condLinkProb]
    simp only [Spin.sum_univ, reduceCtorEq, ↓reduceIte,
      stateClassDensity_minus_plus, stateClassDensity_minus_minus]
    field_simp [hden]
    set invm := (1 - Δ * 2)⁻¹
    have hm : (1 - Δ * 2) * invm = 1 := mul_inv_cancel₀ h1m'
    calc _ = (1 - S - Δ - rp - ru) * ((1 - Δ * 2) * invm) + rp + ru := by ring
      _ = 1 - S - Δ := by rw [hm]; ring
  · rw [stateClassDensity_minus_minus] at hsd
    have hden : S - Δ ≠ 0 := by intro h; apply hsd; rw [h]; ring
    dsimp only [condLinkProb]
    simp only [Spin.sum_univ, reduceCtorEq, ↓reduceIte,
      stateClassDensity_minus_plus, stateClassDensity_minus_minus]
    field_simp [hden]
    set invm := (1 - Δ * 2)⁻¹
    have hm : (1 - Δ * 2) * invm = 1 := mul_inv_cancel₀ h1m'
    calc _ = (S - Δ - rm - rs) * ((1 - Δ * 2) * invm) + rm + rs := by ring
      _ = S - Δ := by rw [hm]; ring

@[simp]
theorem condLinkProb_plus_plus_minus_plus (Δ S rp rm rs ru : ℝ) :
    condLinkProb Δ S rp rm rs ru .plus .plus .minus .plus = rp / (S + Δ) := rfl

@[simp]
theorem condLinkProb_plus_plus_minus_minus (Δ S rp rm rs ru : ℝ) :
    condLinkProb Δ S rp rm rs ru .plus .plus .minus .minus = rs / (S + Δ) := rfl

@[simp]
theorem condLinkProb_minus_plus_plus_plus (Δ S rp rm rs ru : ℝ) :
    condLinkProb Δ S rp rm rs ru .minus .plus .plus .plus = rp / (1 - S - Δ) := rfl

@[simp]
theorem condLinkProb_minus_plus_plus_minus (Δ S rp rm rs ru : ℝ) :
    condLinkProb Δ S rp rm rs ru .minus .plus .plus .minus = ru / (1 - S - Δ) := rfl

@[simp]
theorem condLinkProb_plus_minus_minus_plus (Δ S rp rm rs ru : ℝ) :
    condLinkProb Δ S rp rm rs ru .plus .minus .minus .plus = ru / (1 - S + Δ) := rfl

@[simp]
theorem condLinkProb_plus_minus_minus_minus (Δ S rp rm rs ru : ℝ) :
    condLinkProb Δ S rp rm rs ru .plus .minus .minus .minus = rm / (1 - S + Δ) := rfl

@[simp]
theorem condLinkProb_minus_minus_plus_plus (Δ S rp rm rs ru : ℝ) :
    condLinkProb Δ S rp rm rs ru .minus .minus .plus .plus = rs / (S - Δ) := rfl

@[simp]
theorem condLinkProb_minus_minus_plus_minus (Δ S rp rm rs ru : ℝ) :
    condLinkProb Δ S rp rm rs ru .minus .minus .plus .minus = rm / (S - Δ) := rfl

/-- Closed-form inert probability `P(+, + | +, +)` with exact denominator `1 + 2Δ` (Eq. (31)). -/
theorem condLinkProb_plus_plus_plus_plus {Δ S : ℝ} (hsd : S + Δ ≠ 0) (rp rm rs ru : ℝ) :
    condLinkProb Δ S rp rm rs ru .plus .plus .plus .plus =
      (1 - (rp + rs) / (S + Δ)) * ((S + Δ) / (1 + 2 * Δ)) := by
  dsimp [condLinkProb]
  field_simp [hsd]
  ring

/-- Closed-form inert probability `P(-, - | -, +)` with exact denominator `1 - 2Δ` (Eq. (31)). -/
theorem condLinkProb_minus_plus_minus_minus {Δ S : ℝ} (hsd : 1 - S - Δ ≠ 0) (rp rm rs ru : ℝ) :
    condLinkProb Δ S rp rm rs ru .minus .plus .minus .minus =
      (1 - (rp + ru) / (1 - S - Δ)) * ((S - Δ) / (1 - 2 * Δ)) := by
  dsimp [condLinkProb]
  field_simp [hsd]
  ring

/-- Closed-form inert probability `P(+, - | +, -)` with exact denominator `1 + 2Δ` (Eq. (31)). -/
theorem condLinkProb_plus_minus_plus_minus {Δ S : ℝ} (hsd : 1 - S + Δ ≠ 0) (rp rm rs ru : ℝ) :
    condLinkProb Δ S rp rm rs ru .plus .minus .plus .minus =
      (1 - (rm + ru) / (1 - S + Δ)) * ((1 - S + Δ) / (1 + 2 * Δ)) := by
  dsimp [condLinkProb]
  field_simp [hsd]
  ring

/-- Closed-form inert probability `P(-, + | -, -)` with exact denominator `1 - 2Δ` (Eq. (31)). -/
theorem condLinkProb_minus_minus_minus_plus {Δ S : ℝ} (hsd : S - Δ ≠ 0) (rp rm rs ru : ℝ) :
    condLinkProb Δ S rp rm rs ru .minus .minus .minus .plus =
      (1 - (rm + rs) / (S - Δ)) * ((1 - S - Δ) / (1 - 2 * Δ)) := by
  dsimp [condLinkProb]
  field_simp [hsd]
  ring

end ConditionalProbabilities

end Papers.arxiv_2606_05062
