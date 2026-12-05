module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura,
"Cutoff on non-negatively curved chains without symmetric support condition",
arXiv:2609.28518 (v1), https://arxiv.org/abs/2609.28518v1.
Original paper copyright (c) 2026 Kazuki Okamura, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.PositiveRecurrence

/-!
# Directed Step Distances, Return-Path Bounds, and Inverse Transition Bounds

Foundational directed-graph and transition-matrix invariants for finite irreducible Markov chains
without symmetric transition support: unique stationary distributions (`stationaryDist`), directed
step distance and diameter (`directedDist`, `directedDiam`), return-path asymmetry bound and
symmetric support (`returnPathBound`, `HasSymmSupport`), and inverse transition bounds
(`matrixInvMinOffDiag`, `invMinPosEntry`, `invMinOffDiag`).

## Main declarations

* `Papers.arxiv_2609_28518.stationaryDist`,
  `Papers.arxiv_2609_28518.eq_stationaryDist_of_invariant`,
  `Papers.arxiv_2609_28518.stationaryDist_real_singleton_pos`,
  `Papers.arxiv_2609_28518.real_singleton_pos_of_isIrreducible`.
* `Papers.arxiv_2609_28518.directedDist`, `Papers.arxiv_2609_28518.directedDiam`,
  `Papers.arxiv_2609_28518.returnPathBound`, `Papers.arxiv_2609_28518.HasSymmSupport`,
  `Papers.arxiv_2609_28518.exists_directedStep_pred`,
  `Papers.arxiv_2609_28518.exists_directedPath_of_directedDist`,
  `Papers.arxiv_2609_28518.exists_directedDist_eq_one_of_nontrivial`,
  `Papers.arxiv_2609_28518.directedDist_le_returnPathBound_mul`,
  `Papers.arxiv_2609_28518.hasSymmSupport_iff_returnPathBound_eq_one`.
* `Papers.arxiv_2609_28518.matrixInvMinOffDiag`, `Papers.arxiv_2609_28518.invMinPosEntry`,
  `Papers.arxiv_2609_28518.invMinOffDiag`.

## Source correspondence

* `cutoff_asym_arXiv-v1.tex`, Section 1.1
  (`\label{subsec:framework}`, lines 128–180):
  * Stationary distribution $\pi$: `stationaryDist`, `eq_stationaryDist_of_invariant`,
    `stationaryDist_real_singleton_pos`, `real_singleton_pos_of_isIrreducible`.
  * Inverse off-diagonal bound $\Delta(Q)$ and directed step distance $d_P(x \to y)$:
    `matrixInvMinOffDiag`, `invMinOffDiag`, `directedDist`, `directedDist_triangle`,
    `exists_directedPath_of_directedDist`.
  * `\label{def:k}`: `returnPathBound`, `HasSymmSupport`, `one_le_returnPathBound`,
    `hasSymmSupport_iff_returnPathBound_eq_one`.
* `cutoff_asym_arXiv-v1.tex`, Section 2.1–2.2
  (`\label{subsec:varentropy}`, lines 296–299, 367–372, 554–556):
  `invMinPosEntry`, `matrixInvMinOffDiag_le_invMinPosEntry`, `directedDiam`,
  `directedDist_le_returnPathBound_mul`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_28518

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Filter Set Finset
open scoped BigOperators ENNReal NNReal Matrix Topology ProbabilityTheory

/-! ### 1. Stationary distribution of a finite irreducible Markov chain -/

section StationaryDistGeneral
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Every invariant probability measure of an irreducible Markov kernel assigns strictly positive
real mass to each singleton. -/
theorem real_singleton_pos_of_isIrreducible {κ : Kernel X X} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : Measure X} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (x : X) : 0 < π.real {x} :=
  ENNReal.toReal_pos (hπ.apply_singleton_pos_of_isIrreducible x).ne' (measure_ne_top π {x})

end StationaryDistGeneral

section StationaryDistFinite
variable {X : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- The unique invariant probability measure of a finite nonempty irreducible Markov kernel. -/
def stationaryDist (κ : Kernel X X) [IsMarkovKernel κ] [IsIrreducible Measure.count κ] :
    Measure X :=
  (existsUnique_invariant_probabilityMeasure κ).choose

/-- Definitional unfolding of `stationaryDist`. -/
lemma stationaryDist_def (κ : Kernel X X) [IsMarkovKernel κ] [IsIrreducible Measure.count κ] :
    stationaryDist κ = (existsUnique_invariant_probabilityMeasure κ).choose := by rfl

/-- The stationary distribution of a finite nonempty irreducible Markov kernel is a probability
measure. -/
instance instIsProbabilityMeasureStationaryDist (κ : Kernel X X) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] : IsProbabilityMeasure (stationaryDist κ) :=
  (existsUnique_invariant_probabilityMeasure κ).choose_spec.1.1

/-- Explicit theorem form of `IsProbabilityMeasure (stationaryDist κ)`. -/
theorem isProbabilityMeasure_stationaryDist (κ : Kernel X X) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] : IsProbabilityMeasure (stationaryDist κ) :=
  inferInstance

/-- The stationary distribution of a finite nonempty irreducible Markov kernel is `κ`-invariant. -/
theorem invariant_stationaryDist (κ : Kernel X X) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] : κ.Invariant (stationaryDist κ) :=
  (existsUnique_invariant_probabilityMeasure κ).choose_spec.1.2

/-- Uniqueness of `stationaryDist`: every `κ`-invariant probability measure on a finite nonempty
irreducible chain equals `stationaryDist κ`. -/
theorem eq_stationaryDist_of_invariant {κ : Kernel X X} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : Measure X} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) : π = stationaryDist κ :=
  (existsUnique_invariant_probabilityMeasure κ).choose_spec.2 π ⟨‹_›, hπ⟩

/-- Strict positivity of `stationaryDist κ` on singletons in `ℝ≥0∞`. -/
theorem stationaryDist_apply_singleton_pos (κ : Kernel X X) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] (x : X) : 0 < stationaryDist κ {x} :=
  (invariant_stationaryDist κ).apply_singleton_pos_of_isIrreducible x

/-- Strict positivity of `stationaryDist κ` on singletons as real probabilities. -/
theorem stationaryDist_real_singleton_pos (κ : Kernel X X) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] (x : X) : 0 < (stationaryDist κ).real {x} :=
  real_singleton_pos_of_isIrreducible (invariant_stationaryDist κ) x

end StationaryDistFinite

/-! ### 2. Directed step distance, diameter, return-path bound, and symmetric support -/

section DirectedDistBasic
variable {X : Type*} [MeasurableSpace X]

/-- Directed step distance $d_P(x \to y) = \inf\{k \in \mathbb{N} \mid P^k(x, \{y\}) > 0\}$
associated with a transition kernel `κ` (defaulting to `0` if `y` is unreachable from `x`). -/
def directedDist (κ : Kernel X X) (x y : X) : ℕ :=
  sInf {k : ℕ | 0 < ((κ ^ k) x).real {y}}

/-- Definitional unfolding of `directedDist`. -/
lemma directedDist_def (κ : Kernel X X) (x y : X) :
    directedDist κ x y = sInf {k : ℕ | 0 < ((κ ^ k) x).real {y}} := by rfl

@[simp, grind =]
lemma directedDist_self (κ : Kernel X X) (x : X) : directedDist κ x x = 0 := by
  refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
  change 0 < ((κ ^ 0) x).real {x}
  rw [show (κ ^ 0 : Kernel X X) = Kernel.id from rfl, Kernel.id_apply, Measure.real_def,
    Measure.dirac_apply_of_mem (Set.mem_singleton x), ENNReal.toReal_one]
  exact zero_lt_one

/-- Upper bound on `directedDist` from a positive `k`-step transition probability. -/
theorem directedDist_le_of_pow_pos {κ : Kernel X X} {k : ℕ} {x y : X}
    (hk : 0 < ((κ ^ k) x).real {y}) : directedDist κ x y ≤ k :=
  Nat.sInf_le hk

/-- Equivalence between positive real singleton mass and positive `ℝ≥0∞` singleton mass for a
power of a finite kernel. -/
theorem pow_real_singleton_pos_iff (κ : Kernel X X) [IsFiniteKernel κ] (k : ℕ) (x y : X) :
    0 < ((κ ^ k) x).real {y} ↔ 0 < (κ ^ k) x {y} := by
  rw [Measure.real_def, ENNReal.toReal_pos_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, measure_lt_top ((κ ^ k) x) {y}⟩⟩

/-- Under counting-measure irreducibility of a finite kernel, the `directedDist κ x y`-step
transition probability from `x` to `y` is strictly positive. -/
theorem pow_real_singleton_pos_of_directedDist (κ : Kernel X X) [IsFiniteKernel κ]
    [IsIrreducible Measure.count κ] (x y : X) :
    0 < ((κ ^ (directedDist κ x y)) x).real {y} := by
  obtain ⟨n, hn⟩ := exists_pos_pow_apply_singleton (κ := κ) x y
  exact Nat.sInf_mem (s := {k : ℕ | 0 < ((κ ^ k) x).real {y}})
    ⟨n, (pow_real_singleton_pos_iff κ n x y).mpr hn⟩

/-- Directed triangle inequality $d_P(x \to z) \le d_P(x \to y) + d_P(y \to z)$ for an
irreducible finite kernel. -/
theorem directedDist_triangle (κ : Kernel X X) [IsFiniteKernel κ]
    [IsIrreducible Measure.count κ] (x y z : X) :
    directedDist κ x z ≤ directedDist κ x y + directedDist κ y z := by
  have hxy :=
    (pow_real_singleton_pos_iff κ _ x y).mp (pow_real_singleton_pos_of_directedDist κ x y)
  have hyz :=
    (pow_real_singleton_pos_iff κ _ y z).mp (pow_real_singleton_pos_of_directedDist κ y z)
  exact directedDist_le_of_pow_pos
    ((pow_real_singleton_pos_iff κ _ x z).mpr (pow_add_apply_pos hxy hyz))

/-- Product of one-step real transition probabilities along any finite path lower-bounds the
multi-step real transition probability between its endpoints. -/
theorem prod_apply_le_pow_real_singleton (κ : Kernel X X) [IsFiniteKernel κ] {ℓ : ℕ}
    (p : Fin (ℓ + 1) → X) :
    ∏ i : Fin ℓ, (κ (p i.castSucc)).real {p i.succ} ≤ ((κ ^ ℓ) (p 0)).real {p (Fin.last ℓ)} := by
  induction ℓ with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty, Fin.last_zero,
      show (κ ^ 0 : Kernel X X) = Kernel.id from rfl, Kernel.id_apply, Measure.real_def,
      Measure.dirac_apply_of_mem (Set.mem_singleton (p 0)), ENNReal.toReal_one]
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    have hprev := ih (fun j : Fin (m + 1) ↦ p j.castSucc)
    simp only [Fin.castSucc_zero] at hprev
    have hck := pow_apply_singleton_mul_le_pow_add_apply κ m 1 (p 0)
      (p (Fin.last m).castSucc) (s := {p (Fin.last (m + 1))})
    rw [pow_one] at hck
    have hstep : ((κ ^ m) (p 0)).real {p (Fin.last m).castSucc} *
        (κ (p (Fin.last m).castSucc)).real {p (Fin.last m).succ} ≤
        ((κ ^ (m + 1)) (p 0)).real {p (Fin.last (m + 1))} := by
      simpa only [Measure.real_def, ENNReal.toReal_mul, Fin.succ_last] using
        ENNReal.toReal_mono (measure_ne_top ((κ ^ (m + 1)) (p 0)) _) hck
    exact (mul_le_mul_of_nonneg_right hprev measureReal_nonneg).trans hstep

/-- Symmetry of the one-step transition support: `(κ x).real {y} > 0 ↔ (κ y).real {x} > 0`
for all `x, y : X`. -/
def HasSymmSupport (κ : Kernel X X) : Prop :=
  ∀ x y : X, 0 < (κ x).real {y} ↔ 0 < (κ y).real {x}

/-- Definitional unfolding of `HasSymmSupport`. -/
lemma hasSymmSupport_def (κ : Kernel X X) :
    HasSymmSupport κ = ∀ x y : X, 0 < (κ x).real {y} ↔ 0 < (κ y).real {x} := by rfl

@[simp, grind =]
lemma hasSymmSupport_iff (κ : Kernel X X) :
    HasSymmSupport κ ↔ ∀ x y : X, 0 < (κ x).real {y} ↔ 0 < (κ y).real {x} := by rfl

end DirectedDistBasic

section DirectedDistSingletons
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

private lemma pow_zero_real_singleton_eq_zero_of_ne (κ : Kernel X X) {x y : X} (hxy : x ≠ y) :
    ((κ ^ 0) x).real {y} = 0 := by
  rw [show (κ ^ 0 : Kernel X X) = Kernel.id from rfl, Kernel.id_apply, Measure.real_def,
    Measure.dirac_apply' x (measurableSet_singleton y),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxy), ENNReal.toReal_zero]

/-- Characterization of unit directed step distance: $d_P(x \to y) = 1$ if and only if $x \ne y$
and `(κ x).real {y} > 0`. -/
theorem directedDist_eq_one_iff (κ : Kernel X X) (x y : X) :
    directedDist κ x y = 1 ↔ x ≠ y ∧ 0 < (κ x).real {y} := by
  constructor
  · intro h
    have hne : x ≠ y := by rintro rfl; rw [directedDist_self] at h; exact Nat.zero_ne_one h
    have hnonempty : {k : ℕ | 0 < ((κ ^ k) x).real {y}}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [directedDist_def, hempty, Nat.sInf_empty] at h; exact Nat.zero_ne_one h
    have hmem : 1 ∈ {k : ℕ | 0 < ((κ ^ k) x).real {y}} := h ▸ Nat.sInf_mem hnonempty
    simpa only [Set.mem_ofPred_eq, pow_one] using And.intro hne hmem
  · rintro ⟨hne, hpos⟩
    have h1 : 1 ∈ {k : ℕ | 0 < ((κ ^ k) x).real {y}} := by
      simpa only [Set.mem_ofPred_eq, pow_one] using hpos
    have hle : directedDist κ x y ≤ 1 := Nat.sInf_le h1
    have hne0 : directedDist κ x y ≠ 0 := fun h0 ↦ by
      have h0mem : 0 ∈ {k : ℕ | 0 < ((κ ^ k) x).real {y}} := h0 ▸ Nat.sInf_mem ⟨1, h1⟩
      simp only [Set.mem_ofPred_eq, pow_zero_real_singleton_eq_zero_of_ne κ hne,
        lt_self_iff_false] at h0mem
    omega

/-- Under irreducibility of a finite kernel, $d_P(x \to y) = 0$ if and only if $x = y$. -/
theorem directedDist_eq_zero_iff (κ : Kernel X X) [IsFiniteKernel κ]
    [IsIrreducible Measure.count κ] (x y : X) :
    directedDist κ x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ directedDist_self κ x⟩
  by_contra hne
  have hpos := pow_real_singleton_pos_of_directedDist κ x y
  rw [h, pow_zero_real_singleton_eq_zero_of_ne κ hne] at hpos; exact lt_irrefl 0 hpos

/-- Under irreducibility of a finite kernel, $0 < d_P(x \to y)$ if and only if $x \ne y$. -/
theorem directedDist_pos_iff_ne (κ : Kernel X X) [IsFiniteKernel κ]
    [IsIrreducible Measure.count κ] (x y : X) :
    0 < directedDist κ x y ↔ x ≠ y := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, directedDist_eq_zero_iff]

/-- Chapman–Kolmogorov predecessor extraction: if `(κ ^ (m + 1)) x {y} > 0` on a countable space,
then there exists `z` with `(κ ^ m) x {z} > 0` and `κ z {y} > 0`. -/
theorem exists_step_of_pow_succ_pos {κ : Kernel X X} [Countable X]
    {m : ℕ} {x y : X} (h : 0 < (κ ^ (m + 1)) x {y}) :
    ∃ z : X, 0 < (κ ^ m) x {z} ∧ 0 < κ z {y} := by
  rw [Nat.add_comm m 1, Kernel.pow_add, pow_one,
    Kernel.comp_apply' _ _ _ (measurableSet_singleton y), lintegral_countable'] at h
  by_contra! hzero
  have hfun : ∀ z : X, κ z {y} * (κ ^ m) x {z} = 0 := fun z ↦ by
    by_cases hz : (κ ^ m) x {z} = 0
    · simp [hz]
    · simp [nonpos_iff_eq_zero.mp (hzero z (pos_iff_ne_zero.mpr hz))]
  simp_rw [hfun, tsum_zero] at h
  exact lt_irrefl 0 h

/-- Predecessor step along a shortest directed path: if `directedDist κ x y = m + 1`, there exists
`z` with `directedDist κ x z = m` and `directedDist κ z y = 1`. -/
theorem exists_directedStep_pred (κ : Kernel X X) [IsFiniteKernel κ]
    [IsIrreducible Measure.count κ] {m : ℕ} {x y : X} (h : directedDist κ x y = m + 1) :
    ∃ z : X, directedDist κ x z = m ∧ directedDist κ z y = 1 := by
  have : Countable X := countable_of_isIrreducible_count (κ := κ)
  obtain ⟨z, hxz, hzy⟩ := exists_step_of_pow_succ_pos
    ((pow_real_singleton_pos_iff κ (m + 1) x y).mp
      (h ▸ pow_real_singleton_pos_of_directedDist κ x y))
  have hxz_le := directedDist_le_of_pow_pos ((pow_real_singleton_pos_iff κ m x z).mpr hxz)
  have hzy_le : directedDist κ z y ≤ 1 := directedDist_le_of_pow_pos
    ((pow_real_singleton_pos_iff κ 1 z y).mpr (by rwa [pow_one]))
  have htri := directedDist_triangle κ x z y
  exact ⟨z, by omega, by omega⟩

/-- Shortest-path extraction for `directedDist`: for any irreducible finite kernel `κ` and states
`x, y : X`, there exists a sequence of `directedDist κ x y` unit-distance transitions from `x` to
`y`. -/
theorem exists_directedPath_of_directedDist (κ : Kernel X X) [IsFiniteKernel κ]
    [IsIrreducible Measure.count κ] (x y : X) :
    ∃ p : Fin (directedDist κ x y + 1) → X, p 0 = x ∧
      p (Fin.last (directedDist κ x y)) = y ∧
      ∀ i : Fin (directedDist κ x y), directedDist κ (p i.castSucc) (p i.succ) = 1 := by
  suffices haux : ∀ (n : ℕ) (u v : X), directedDist κ u v = n →
      ∃ p : Fin (n + 1) → X, p 0 = u ∧ p (Fin.last n) = v ∧
        ∀ i : Fin n, directedDist κ (p i.castSucc) (p i.succ) = 1 from
    haux (directedDist κ x y) x y rfl
  intro n; induction n with
  | zero =>
    exact fun u v huv ↦ ⟨fun _ ↦ u, rfl, (directedDist_eq_zero_iff κ u v).mp huv, Fin.elim0⟩
  | succ m ih =>
    intro u v huv
    obtain ⟨z, huz, hzv⟩ := exists_directedStep_pred κ huv
    obtain ⟨q, hq0, hql, hqstep⟩ := ih u z huz
    let r : Fin (m + 2) → X := @Fin.snoc (m + 1) (fun _ ↦ X) q v
    refine ⟨r, ?_, Fin.snoc_last (α := fun _ ↦ X) v q, fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
    · dsimp only [r]
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc (α := fun _ ↦ X), hq0]
    · dsimp only [r]
      rw [Fin.snoc_castSucc (α := fun _ ↦ X), hql, Fin.succ_last, Fin.snoc_last (α := fun _ ↦ X)]
      exact hzv
    · dsimp only [r]
      rw [Fin.snoc_castSucc (α := fun _ ↦ X), Fin.succ_castSucc,
        Fin.snoc_castSucc (α := fun _ ↦ X)]
      exact hqstep j

/-- On a nontrivial irreducible finite chain, every state `x` has at least one outgoing
unit-distance transition `directedDist κ x y = 1`. -/
theorem exists_directedDist_eq_one_of_nontrivial [Nontrivial X] (κ : Kernel X X)
    [IsFiniteKernel κ] [IsIrreducible Measure.count κ] (x : X) :
    ∃ y : X, directedDist κ x y = 1 := by
  obtain ⟨w, hw⟩ := exists_ne x
  have hpos : 0 < directedDist κ x w := (directedDist_pos_iff_ne κ x w).mpr hw.symm
  obtain ⟨p, hp0, -, hpstep⟩ := exists_directedPath_of_directedDist κ x w
  let i₀ : Fin (directedDist κ x w) := ⟨0, hpos⟩
  have h0 : i₀.castSucc = 0 := rfl
  have hstep := hpstep i₀
  rw [h0, hp0] at hstep
  exact ⟨p i₀.succ, hstep⟩

end DirectedDistSingletons

section DirectedMatrixBridge
variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- Exact entrywise equality between `((κ ^ k) x).real {y}` and `((κ.toMatrix ^ k) x y : ℝ)`. -/
theorem pow_real_singleton_eq_toMatrix_pow (κ : Kernel X X) [IsFiniteKernel κ] (k : ℕ)
    (x y : X) : ((κ ^ k) x).real {y} = ((κ.toMatrix ^ k) x y : ℝ) := by
  rw [← toMatrix_pow κ k, toMatrix_apply, Measure.real_def]; rfl

/-- Bridge between positivity of `((κ ^ k) x).real {y}` and positivity of
`((κ.toMatrix ^ k) x y : ℝ)` on a finite discrete state space. -/
theorem pow_real_singleton_pos_iff_toMatrix_pow_pos (κ : Kernel X X) [IsFiniteKernel κ] (k : ℕ)
    (x y : X) : 0 < ((κ ^ k) x).real {y} ↔ 0 < ((κ.toMatrix ^ k) x y : ℝ) := by
  rw [pow_real_singleton_eq_toMatrix_pow]

end DirectedMatrixBridge

section DirectedDiamAndReturnBound
variable {X : Type*} [Fintype X] [MeasurableSpace X]

/-- Directed diameter $\mathrm{diam}(\mathcal{X}) = \max_{x, y \in \mathcal{X}} d_P(x \to y)$ of a
finite state space under `κ`. -/
def directedDiam (κ : Kernel X X) : ℕ :=
  Finset.univ.sup (fun p : X × X ↦ directedDist κ p.1 p.2)

/-- Definitional unfolding of `directedDiam`. -/
lemma directedDiam_def (κ : Kernel X X) :
    directedDiam κ = Finset.univ.sup (fun p : X × X ↦ directedDist κ p.1 p.2) := by rfl

/-- Every pairwise directed step distance is bounded above by `directedDiam κ`. -/
theorem directedDist_le_directedDiam (κ : Kernel X X) (x y : X) :
    directedDist κ x y ≤ directedDiam κ :=
  Finset.le_sup (f := fun p : X × X ↦ directedDist κ p.1 p.2) (Finset.mem_univ (x, y))

/-- On a nonempty finite state space, `directedDiam κ` is attained by some pair of states. -/
theorem exists_directedDist_eq_directedDiam [Nonempty X] (κ : Kernel X X) :
    ∃ x y : X, directedDist κ x y = directedDiam κ := by
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun p : X × X ↦ directedDist κ p.1 p.2)
  exact ⟨p.1, p.2, hp.symm⟩

/-- Return-path asymmetry bound
$k_{(\mathcal{X}, P)} = \max\{d_P(y \to x) \mid d_P(x \to y) = 1\}$ of a finite state space under
`κ` (defaulting to `0` if no unit-distance transition exists). -/
def returnPathBound (κ : Kernel X X) : ℕ :=
  (Finset.univ.filter (fun p : X × X ↦ directedDist κ p.1 p.2 = 1)).sup
    (fun p ↦ directedDist κ p.2 p.1)

/-- Definitional unfolding of `returnPathBound`. -/
lemma returnPathBound_def (κ : Kernel X X) :
    returnPathBound κ =
      (Finset.univ.filter (fun p : X × X ↦ directedDist κ p.1 p.2 = 1)).sup
        (fun p ↦ directedDist κ p.2 p.1) := by rfl

/-- Every allowed off-diagonal transition $d_P(x \to y) = 1$ admits a return path of length at
most `returnPathBound κ`. -/
theorem directedDist_symm_le_returnPathBound {κ : Kernel X X} {x y : X}
    (hxy : directedDist κ x y = 1) : directedDist κ y x ≤ returnPathBound κ :=
  Finset.le_sup (f := fun p : X × X ↦ directedDist κ p.2 p.1)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (x, y), hxy⟩)

end DirectedDiamAndReturnBound

section DirectedIrreducibleFinite
variable {X : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- For an irreducible finite kernel, `directedDiam κ = 0` if and only if `X` is a subsingleton. -/
theorem directedDiam_eq_zero_iff_subsingleton (κ : Kernel X X) [IsFiniteKernel κ]
    [IsIrreducible Measure.count κ] : directedDiam κ = 0 ↔ Subsingleton X := by
  refine ⟨fun h ↦ ⟨fun x y ↦ (directedDist_eq_zero_iff κ x y).mp ?_⟩, fun h ↦ ?_⟩
  · have hle := directedDist_le_directedDiam κ x y; omega
  · rw [directedDiam_def]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun p _ ↦ ?_)
    rw [Subsingleton.elim p.1 p.2, directedDist_self]

/-- On a nontrivial finite irreducible Markov chain, `1 ≤ directedDiam κ`. -/
theorem one_le_directedDiam [Nontrivial X] (κ : Kernel X X) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] : 1 ≤ directedDiam κ := by
  have hne : directedDiam κ ≠ 0 :=
    (directedDiam_eq_zero_iff_subsingleton κ).not.mpr (not_subsingleton X)
  omega

/-- Path-reversal inequality $d_P(x \to y) \le k_{(\mathcal{X}, P)}\,d_P(y \to x)$ for any
irreducible finite kernel. -/
theorem directedDist_le_returnPathBound_mul (κ : Kernel X X) [IsFiniteKernel κ]
    [IsIrreducible Measure.count κ] (x y : X) :
    directedDist κ x y ≤ returnPathBound κ * directedDist κ y x := by
  have hchain : ∀ (n : ℕ) (p : Fin (n + 1) → X),
      (∀ i : Fin n, directedDist κ (p i.castSucc) (p i.succ) = 1) →
        directedDist κ (p (Fin.last n)) (p 0) ≤ returnPathBound κ * n := by
    intro n; induction n with
    | zero => intro p _; simp [Fin.last_zero]
    | succ m ih =>
      intro p hp
      have hprev := ih (fun j : Fin (m + 1) ↦ p j.castSucc) (fun j ↦ by
        simpa only [Fin.succ_castSucc] using hp j.castSucc)
      simp only [Fin.castSucc_zero] at hprev
      have hlast : directedDist κ (p (Fin.last (m + 1))) (p (Fin.last m).castSucc) ≤
          returnPathBound κ :=
        directedDist_symm_le_returnPathBound (by simpa only [Fin.succ_last] using hp (Fin.last m))
      calc directedDist κ (p (Fin.last (m + 1))) (p 0)
          ≤ directedDist κ (p (Fin.last (m + 1))) (p (Fin.last m).castSucc) +
              directedDist κ (p (Fin.last m).castSucc) (p 0) := directedDist_triangle κ _ _ _
        _ ≤ returnPathBound κ + returnPathBound κ * m := add_le_add hlast hprev
        _ = returnPathBound κ * (m + 1) := by ring
  obtain ⟨p, hp0, hpl, hpstep⟩ := exists_directedPath_of_directedDist κ y x
  simpa only [hp0, hpl] using hchain (directedDist κ y x) p hpstep

/-- On a nontrivial finite irreducible Markov chain, `returnPathBound κ` is attained at some
unit-distance transition `d_P(x → y) = 1`. -/
theorem exists_directedDist_eq_returnPathBound [Nontrivial X] (κ : Kernel X X) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] :
    ∃ x y : X, directedDist κ x y = 1 ∧ directedDist κ y x = returnPathBound κ := by
  obtain ⟨x₀, _⟩ := exists_pair_ne X
  obtain ⟨y₀, hy₀⟩ := exists_directedDist_eq_one_of_nontrivial κ x₀
  have hne : (Finset.univ.filter (fun p : X × X ↦ directedDist κ p.1 p.2 = 1)).Nonempty :=
    ⟨(x₀, y₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀⟩⟩
  obtain ⟨p, hp_mem, hp_eq⟩ := Finset.exists_mem_eq_sup _ hne (fun p : X × X ↦
    directedDist κ p.2 p.1)
  exact ⟨p.1, p.2, (Finset.mem_filter.mp hp_mem).2, hp_eq.symm⟩

/-- On a nontrivial finite irreducible Markov chain, `1 ≤ returnPathBound κ`. -/
theorem one_le_returnPathBound [Nontrivial X] (κ : Kernel X X) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] : 1 ≤ returnPathBound κ := by
  obtain ⟨x, y, hxy, hyx⟩ := exists_directedDist_eq_returnPathBound κ
  have hpos := (directedDist_pos_iff_ne κ y x).mpr ((directedDist_eq_one_iff κ x y).mp hxy).1.symm
  omega

/-- On a nontrivial finite irreducible Markov chain, the transition support of `κ` is symmetric if
and only if `returnPathBound κ = 1`. -/
theorem hasSymmSupport_iff_returnPathBound_eq_one [Nontrivial X] (κ : Kernel X X)
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] :
    HasSymmSupport κ ↔ returnPathBound κ = 1 := by
  constructor
  · intro hsymm
    refine le_antisymm ?_ (one_le_returnPathBound κ)
    rw [returnPathBound_def]
    refine Finset.sup_le fun p hp ↦ ?_
    obtain ⟨hne, hpos⟩ := (directedDist_eq_one_iff κ p.1 p.2).mp (Finset.mem_filter.mp hp).2
    exact le_of_eq ((directedDist_eq_one_iff κ p.2 p.1).mpr ⟨hne.symm, (hsymm p.1 p.2).mp hpos⟩)
  · intro hk
    have hdir : ∀ x y : X, 0 < (κ x).real {y} → 0 < (κ y).real {x} := fun x y hxy ↦ by
      by_cases heq : x = y
      · subst heq; exact hxy
      · have h1 : directedDist κ x y = 1 := (directedDist_eq_one_iff κ x y).mpr ⟨heq, hxy⟩
        have hle : directedDist κ y x ≤ 1 := hk ▸ directedDist_symm_le_returnPathBound h1
        have hpos : 0 < directedDist κ y x := (directedDist_pos_iff_ne κ y x).mpr (Ne.symm heq)
        exact ((directedDist_eq_one_iff κ y x).mp (by omega)).2
    exact fun x y ↦ ⟨hdir x y, hdir y x⟩

end DirectedIrreducibleFinite

/-! ### 3. Inverse transition bounds $\Delta(Q)$, $\widetilde{\Delta}(Q)$, and Moore bound -/

section InvMinBounds
variable {X : Type*} [Fintype X]

/-- Maximum inverse off-diagonal positive entry
$\Delta(Q) = \max\{Q(x, y)^{-1} \mid x \ne y,\ Q(x, y) > 0\}$ of a real matrix `Q` on a finite
state space (defaulting to `1` when `Q` has no strictly positive off-diagonal entry). -/
def matrixInvMinOffDiag (Q : Matrix X X ℝ) : ℝ := by
  classical
  let s := Finset.univ.filter (fun p : X × X ↦ p.1 ≠ p.2 ∧ 0 < Q p.1 p.2)
  exact if h : s.Nonempty then s.sup' h (fun p ↦ (Q p.1 p.2)⁻¹) else 1

/-- Definitional unfolding of `matrixInvMinOffDiag`. -/
lemma matrixInvMinOffDiag_def (Q : Matrix X X ℝ)
    [inst : DecidablePred (fun p : X × X ↦ p.1 ≠ p.2 ∧ 0 < Q p.1 p.2)] :
    matrixInvMinOffDiag Q =
      if h : (Finset.univ.filter (fun p : X × X ↦ p.1 ≠ p.2 ∧ 0 < Q p.1 p.2)).Nonempty then
        (Finset.univ.filter (fun p : X × X ↦ p.1 ≠ p.2 ∧ 0 < Q p.1 p.2)).sup' h
          (fun p ↦ (Q p.1 p.2)⁻¹)
      else 1 := by
  unfold matrixInvMinOffDiag
  let G : DecidablePred (fun p : X × X ↦ p.1 ≠ p.2 ∧ 0 < Q p.1 p.2) → ℝ := fun d ↦
    let s := @Finset.filter (X × X) (fun p ↦ p.1 ≠ p.2 ∧ 0 < Q p.1 p.2) d Finset.univ
    if h : s.Nonempty then s.sup' h (fun p ↦ (Q p.1 p.2)⁻¹) else 1
  exact congrArg G (Subsingleton.elim _ inst)

/-- Maximum inverse positive entry $\widetilde{\Delta}(Q) = \max\{Q(x, y)^{-1} \mid Q(x, y) > 0\}$
of a real matrix `Q` on a finite state space (defaulting to `1` when `Q` has no strictly positive
entry). -/
def invMinPosEntry (Q : Matrix X X ℝ) : ℝ := by
  classical
  let s := Finset.univ.filter (fun p : X × X ↦ 0 < Q p.1 p.2)
  exact if h : s.Nonempty then s.sup' h (fun p ↦ (Q p.1 p.2)⁻¹) else 1

/-- Definitional unfolding of `invMinPosEntry`. -/
lemma invMinPosEntry_def (Q : Matrix X X ℝ)
    [inst : DecidablePred (fun p : X × X ↦ 0 < Q p.1 p.2)] :
    invMinPosEntry Q =
      if h : (Finset.univ.filter (fun p : X × X ↦ 0 < Q p.1 p.2)).Nonempty then
        (Finset.univ.filter (fun p : X × X ↦ 0 < Q p.1 p.2)).sup' h (fun p ↦ (Q p.1 p.2)⁻¹)
      else 1 := by
  unfold invMinPosEntry
  let G : DecidablePred (fun p : X × X ↦ 0 < Q p.1 p.2) → ℝ := fun d ↦
    let s := @Finset.filter (X × X) (fun p ↦ 0 < Q p.1 p.2) d Finset.univ
    if h : s.Nonempty then s.sup' h (fun p ↦ (Q p.1 p.2)⁻¹) else 1
  exact congrArg G (Subsingleton.elim (Classical.decPred _) inst)

/-- Every strictly positive off-diagonal entry satisfies `(Q x y)⁻¹ ≤ matrixInvMinOffDiag Q`. -/
theorem inv_le_matrixInvMinOffDiag {Q : Matrix X X ℝ} {x y : X} (hne : x ≠ y) (hpos : 0 < Q x y) :
    (Q x y)⁻¹ ≤ matrixInvMinOffDiag Q := by
  classical
  have hmem : (x, y) ∈ Finset.univ.filter (fun p : X × X ↦ p.1 ≠ p.2 ∧ 0 < Q p.1 p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hpos⟩
  rw [matrixInvMinOffDiag_def, dite_eq_left ⟨(x, y), hmem⟩]
  exact Finset.le_sup' (fun p : X × X ↦ (Q p.1 p.2)⁻¹) hmem

/-- Upper-bound criterion for `matrixInvMinOffDiag` when `1 ≤ C`. -/
theorem matrixInvMinOffDiag_le_of_forall {Q : Matrix X X ℝ} {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ x y : X, x ≠ y → 0 < Q x y → (Q x y)⁻¹ ≤ C) : matrixInvMinOffDiag Q ≤ C := by
  classical
  rw [matrixInvMinOffDiag_def]; split_ifs with hne
  · exact Finset.sup'_le hne _ fun p hp ↦
      h p.1 p.2 (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
  · exact hC

/-- Whenever all off-diagonal entries of `Q` are at most `1`, `1 ≤ matrixInvMinOffDiag Q`. -/
theorem one_le_matrixInvMinOffDiag {Q : Matrix X X ℝ} (hQ : ∀ x y : X, x ≠ y → Q x y ≤ 1) :
    1 ≤ matrixInvMinOffDiag Q := by
  classical
  rw [matrixInvMinOffDiag_def]; split_ifs with hne
  · obtain ⟨p, hp⟩ := hne
    obtain ⟨hneq, hpos⟩ := (Finset.mem_filter.mp hp).2
    exact ((one_le_inv₀ hpos).mpr (hQ p.1 p.2 hneq)).trans
      (Finset.le_sup' (fun q : X × X ↦ (Q q.1 q.2)⁻¹) hp)
  · exact le_rfl

/-- Every strictly positive entry satisfies `(Q x y)⁻¹ ≤ invMinPosEntry Q`. -/
theorem inv_le_invMinPosEntry {Q : Matrix X X ℝ} {x y : X} (hpos : 0 < Q x y) :
    (Q x y)⁻¹ ≤ invMinPosEntry Q := by
  classical
  have hmem : (x, y) ∈ Finset.univ.filter (fun p : X × X ↦ 0 < Q p.1 p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
  rw [invMinPosEntry_def, dite_eq_left ⟨(x, y), hmem⟩]
  exact Finset.le_sup' (fun p : X × X ↦ (Q p.1 p.2)⁻¹) hmem

/-- Upper-bound criterion for `invMinPosEntry` when `1 ≤ C`. -/
theorem invMinPosEntry_le_of_forall {Q : Matrix X X ℝ} {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ x y : X, 0 < Q x y → (Q x y)⁻¹ ≤ C) : invMinPosEntry Q ≤ C := by
  classical
  rw [invMinPosEntry_def]; split_ifs with hne
  · exact Finset.sup'_le hne _ fun p hp ↦ h p.1 p.2 (Finset.mem_filter.mp hp).2
  · exact hC

/-- Whenever all entries of `Q` are at most `1`, `1 ≤ invMinPosEntry Q`. -/
theorem one_le_invMinPosEntry_of_le_one {Q : Matrix X X ℝ} (hQ : ∀ x y : X, Q x y ≤ 1) :
    1 ≤ invMinPosEntry Q := by
  classical
  rw [invMinPosEntry_def]; split_ifs with hne
  · obtain ⟨p, hp⟩ := hne
    exact ((one_le_inv₀ (Finset.mem_filter.mp hp).2).mpr (hQ p.1 p.2)).trans
      (Finset.le_sup' (fun q : X × X ↦ (Q q.1 q.2)⁻¹) hp)
  · exact le_rfl

/-- For any row-stochastic matrix `Q`, `1 ≤ invMinPosEntry Q`. -/
theorem one_le_invMinPosEntry {Q : Matrix X X ℝ} (hQ : IsStochasticMatrix Q) :
    1 ≤ invMinPosEntry Q :=
  one_le_invMinPosEntry_of_le_one fun x y ↦
    (Finset.single_le_sum (fun z _ ↦ hQ.nonneg x z) (Finset.mem_univ y)).trans_eq (hQ.row_sum x)

/-- Whenever `Q` has at least one strictly positive off-diagonal entry,
`matrixInvMinOffDiag Q ≤ invMinPosEntry Q`. -/
theorem matrixInvMinOffDiag_le_invMinPosEntry_of_exists {Q : Matrix X X ℝ}
    (hex : ∃ x y : X, x ≠ y ∧ 0 < Q x y) : matrixInvMinOffDiag Q ≤ invMinPosEntry Q := by
  classical
  obtain ⟨x, y, hne, hpos⟩ := hex
  have hmem : (x, y) ∈ Finset.univ.filter (fun p : X × X ↦ p.1 ≠ p.2 ∧ 0 < Q p.1 p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hpos⟩
  rw [matrixInvMinOffDiag_def, dite_eq_left ⟨(x, y), hmem⟩]
  exact Finset.sup'_le _ _ fun p hp ↦ inv_le_invMinPosEntry (Finset.mem_filter.mp hp).2.2

/-- Whenever all entries of `Q` are bounded above by `1` (in particular for every row-stochastic
matrix), `matrixInvMinOffDiag Q ≤ invMinPosEntry Q`. -/
theorem matrixInvMinOffDiag_le_invMinPosEntry {Q : Matrix X X ℝ} (hQ : ∀ x y : X, Q x y ≤ 1) :
    matrixInvMinOffDiag Q ≤ invMinPosEntry Q :=
  matrixInvMinOffDiag_le_of_forall (one_le_invMinPosEntry_of_le_one hQ) fun _ _ _ hpos ↦
    inv_le_invMinPosEntry hpos

end InvMinBounds

section KernelToMatrixMap
variable {X : Type*} [MeasurableSpace X]

private lemma toMatrix_map_toReal_apply (κ : Kernel X X) (x y : X) :
    (κ.toMatrix.map NNReal.toReal) x y = (κ x).real {y} := by
  rw [Matrix.map_apply, toMatrix_apply, Measure.real_def]; rfl

end KernelToMatrixMap

section KernelInvMinOffDiag
variable {X : Type*} [Fintype X] [MeasurableSpace X]

/-- Off-diagonal inverse transition bound
$\Delta(\kappa) = \max\{\kappa(x, \{y\})_{\mathbb{R}}^{-1} \mid x \ne y,\ \kappa(x, \{y\}) > 0\}$
of a transition kernel `κ` on a finite state space (defaulting to `1` if no strictly positive
off-diagonal transition exists). -/
def invMinOffDiag (κ : Kernel X X) : ℝ :=
  matrixInvMinOffDiag (κ.toMatrix.map NNReal.toReal)

/-- Definitional unfolding of `invMinOffDiag`. -/
lemma invMinOffDiag_def (κ : Kernel X X) :
    invMinOffDiag κ = matrixInvMinOffDiag (κ.toMatrix.map NNReal.toReal) := by rfl

/-- Pointwise bound `((κ x).real {y})⁻¹ ≤ invMinOffDiag κ` for every allowed off-diagonal
transition. -/
theorem inv_le_invMinOffDiag {κ : Kernel X X} {x y : X} (hne : x ≠ y)
    (hpos : 0 < (κ x).real {y}) : ((κ x).real {y})⁻¹ ≤ invMinOffDiag κ := by
  rw [invMinOffDiag_def]
  rw [← toMatrix_map_toReal_apply κ x y] at hpos ⊢
  exact inv_le_matrixInvMinOffDiag hne hpos

/-- Upper-bound criterion for `invMinOffDiag` when `1 ≤ C`. -/
theorem invMinOffDiag_le_of_forall {κ : Kernel X X} {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ x y : X, x ≠ y → 0 < (κ x).real {y} → ((κ x).real {y})⁻¹ ≤ C) :
    invMinOffDiag κ ≤ C := by
  rw [invMinOffDiag_def]
  refine matrixInvMinOffDiag_le_of_forall hC fun x y hne hpos ↦ ?_
  rw [toMatrix_map_toReal_apply] at hpos ⊢; exact h x y hne hpos

/-- For every Markov kernel `κ` on a finite state space, `1 ≤ invMinOffDiag κ`. -/
theorem one_le_invMinOffDiag (κ : Kernel X X) [IsMarkovKernel κ] : 1 ≤ invMinOffDiag κ := by
  rw [invMinOffDiag_def]
  refine one_le_matrixInvMinOffDiag fun x y _ ↦ ?_
  rw [toMatrix_map_toReal_apply]
  exact (measureReal_mono (Set.subset_univ {y})).trans_eq probReal_univ

end KernelInvMinOffDiag

end Papers.arxiv_2609_28518

end
