module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "A Capacitary
   Approach to Semilinear Elliptic Inequalities with Potentials on Weighted Graphs",
   arXiv:2606.19650 (v1), https://arxiv.org/abs/2606.19650. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19650.CapacitaryNonexistence

/-!
# Sharpness Counterexample: Weighted Half-Line Graph, Potential, and Cutoff Estimates

This module formalizes the weighted half-line graph $(\mathbb{N}, \omega, \mu)$, the potential $w$,
the ground-state harmonic profile $H$, the radial cutoff family $\varphi_R$ with its $H$-Laplacian
upper bound, and the annular escape property from Section 6 of Mohamed Jleli and Bessem Samet,
*A Capacitary Approach to Semilinear Elliptic Inequalities with Potentials on Weighted Graphs*
(`arXiv:2606.19650v1`). All results are proved under standard Lean axioms.

## Main declarations

- **Graph, potential, and harmonic profile**:
  `Papers.arxiv_2606_19650.sharpnessDim`,
  `Papers.arxiv_2606_19650.one_lt_sharpnessDim`,
  `Papers.arxiv_2606_19650.sharpnessEdgeSeq`,
  `Papers.arxiv_2606_19650.sharpnessEdgeSeq_zero`,
  `Papers.arxiv_2606_19650.sharpnessEdgeSeq_pos`,
  `Papers.arxiv_2606_19650.sharpnessWeight`,
  `Papers.arxiv_2606_19650.sharpnessMeasure`,
  `Papers.arxiv_2606_19650.sharpnessMeasure_pos`,
  `Papers.arxiv_2606_19650.isLocallyFiniteWeight_sharpnessWeight`,
  `Papers.arxiv_2606_19650.isGraphWeight_sharpnessWeight`,
  `Papers.arxiv_2606_19650.neighborFinset_sharpnessWeight_zero`,
  `Papers.arxiv_2606_19650.neighborFinset_sharpnessWeight_succ`,
  `Papers.arxiv_2606_19650.connected_supportGraph_sharpnessWeight`,
  `Papers.arxiv_2606_19650.sharpnessNonlinearWeight`,
  `Papers.arxiv_2606_19650.sharpnessPotential`,
  `Papers.arxiv_2606_19650.sharpnessHarmonic`,
  `Papers.arxiv_2606_19650.sharpnessHarmonic_pos`,
  `Papers.arxiv_2606_19650.muLaplacian_sharpnessHarmonic_add_potential`,
  `Papers.arxiv_2606_19650.gstWeight_sharpnessWeight_self_succ`,
  `Papers.arxiv_2606_19650.gstMeasure_sharpnessMeasure_zero`,
  `Papers.arxiv_2606_19650.gstMeasure_sharpnessMeasure_succ`.
- **Cutoff family and annular escape**:
  `Papers.arxiv_2606_19650.sharpnessCutoff`,
  `Papers.arxiv_2606_19650.sharpnessCapSet`,
  `Papers.arxiv_2606_19650.sharpnessCapFinset`,
  `Papers.arxiv_2606_19650.sharpnessCutoff_mem_Icc`,
  `Papers.arxiv_2606_19650.finite_support_sharpnessCutoff`,
  `Papers.arxiv_2606_19650.tendsto_sharpnessCutoff_atTop`,
  `Papers.arxiv_2606_19650.exists_posPart_neg_muHLaplacian_sharpnessCutoff_le`,
  `Papers.arxiv_2606_19650.exists_posPart_neg_muHLaplacian_quinticCutoff_le`,
  `Papers.arxiv_2606_19650.escapesToInfinity_sharpnessCapSet`.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2606.19650v1`),
Section 6, including `\eqref{vf-ex2}`, `\eqref{w-f-ex2}`,
`\eqref{Deltavarphi-ex2}`, and `\eqref{DeltaH-ex2}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal Topology

namespace Papers.arxiv_2606_19650

open WeightedGraph

/-! ### Graph, Weights, Potential, and Harmonic Profile -/

section SharpnessGraph

/-- The effective dimension parameter $D = 1 + \frac{2}{\sigma - 1} + \varepsilon$. -/
noncomputable def sharpnessDim (σ ε : ℝ) : ℝ := 1 + 2 / (σ - 1) + ε

lemma sharpnessDim_def (σ ε : ℝ) : sharpnessDim σ ε = 1 + 2 / (σ - 1) + ε := rfl

/-- When $\sigma > 1$ and $\varepsilon > 0$, the dimension parameter satisfies $D > 1$. -/
theorem one_lt_sharpnessDim {σ ε : ℝ} (hσ : 1 < σ) (hε : 0 < ε) :
    1 < sharpnessDim σ ε := by
  rw [sharpnessDim_def]
  have h1 : 0 < 2 / (σ - 1) := div_pos (by norm_num) (sub_pos.mpr hσ)
  linarith

/-- The edge weight sequence $c_n = (n + 1)^{D - 1}$ for $n \in \mathbb{N}$. -/
noncomputable def sharpnessEdgeSeq (σ ε : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ (sharpnessDim σ ε - 1)

lemma sharpnessEdgeSeq_def (σ ε : ℝ) (n : ℕ) :
    sharpnessEdgeSeq σ ε n = ((n : ℝ) + 1) ^ (sharpnessDim σ ε - 1) := rfl

@[simp, grind =] lemma sharpnessEdgeSeq_zero (σ ε : ℝ) : sharpnessEdgeSeq σ ε 0 = 1 := by
  simp [sharpnessEdgeSeq_def]

/-- Positivity of $c_n = (n + 1)^{D - 1}$ for all $n \in \mathbb{N}$. -/
theorem sharpnessEdgeSeq_pos (σ ε : ℝ) (n : ℕ) : 0 < sharpnessEdgeSeq σ ε n := by
  rw [sharpnessEdgeSeq_def]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Nearest-neighbor edge weight on $\mathbb{N}$ defined by
$\omega_{n, n+1} = \omega_{n+1, n} = c_n$ and $\omega_{m, n} = 0$ otherwise. -/
noncomputable def sharpnessWeight (σ ε : ℝ) (m n : ℕ) : ℝ :=
  if n = m + 1 then sharpnessEdgeSeq σ ε m
  else if m = n + 1 then sharpnessEdgeSeq σ ε n
  else 0

lemma sharpnessWeight_def (σ ε : ℝ) (m n : ℕ) :
    sharpnessWeight σ ε m n =
      if n = m + 1 then sharpnessEdgeSeq σ ε m
      else if m = n + 1 then sharpnessEdgeSeq σ ε n
      else 0 := rfl

@[simp, grind =] lemma sharpnessWeight_self_succ (σ ε : ℝ) (n : ℕ) :
    sharpnessWeight σ ε n (n + 1) = sharpnessEdgeSeq σ ε n := by
  simp [sharpnessWeight_def]

@[simp, grind =] lemma sharpnessWeight_succ_self (σ ε : ℝ) (n : ℕ) :
    sharpnessWeight σ ε (n + 1) n = sharpnessEdgeSeq σ ε n := by
  rw [sharpnessWeight_def]
  split_ifs with h1 h2
  · omega
  · rfl
  · omega

@[simp, grind =] lemma sharpnessWeight_self (σ ε : ℝ) (n : ℕ) :
    sharpnessWeight σ ε n n = 0 := by
  rw [sharpnessWeight_def]
  split_ifs <;> first | rfl | omega

lemma sharpnessWeight_of_ne (σ ε : ℝ) {m n : ℕ} (h1 : n ≠ m + 1) (h2 : m ≠ n + 1) :
    sharpnessWeight σ ε m n = 0 := by
  rw [sharpnessWeight_def]
  simp [h1, h2]

lemma sharpnessWeight_symm (σ ε : ℝ) (m n : ℕ) :
    sharpnessWeight σ ε m n = sharpnessWeight σ ε n m := by
  rw [sharpnessWeight_def, sharpnessWeight_def]
  split_ifs <;> first | rfl | omega

lemma sharpnessWeight_nonneg (σ ε : ℝ) (m n : ℕ) :
    0 ≤ sharpnessWeight σ ε m n := by
  rw [sharpnessWeight_def]
  split_ifs
  · exact (sharpnessEdgeSeq_pos σ ε m).le
  · exact (sharpnessEdgeSeq_pos σ ε n).le
  · exact le_rfl

/-- Vertex measure $\mu(0) = c_0$ and $\mu(n + 1) = c_{n + 1} + c_n$, matching the convention
$c_{-1} = 0$. -/
noncomputable def sharpnessMeasure (σ ε : ℝ) : ℕ → ℝ
  | 0 => sharpnessEdgeSeq σ ε 0
  | n + 1 => sharpnessEdgeSeq σ ε (n + 1) + sharpnessEdgeSeq σ ε n

lemma sharpnessMeasure_def_zero (σ ε : ℝ) :
    sharpnessMeasure σ ε 0 = sharpnessEdgeSeq σ ε 0 := rfl

lemma sharpnessMeasure_def_succ (σ ε : ℝ) (n : ℕ) :
    sharpnessMeasure σ ε (n + 1) = sharpnessEdgeSeq σ ε (n + 1) + sharpnessEdgeSeq σ ε n := rfl

@[simp, grind =] lemma sharpnessMeasure_zero (σ ε : ℝ) : sharpnessMeasure σ ε 0 = 1 := by
  rw [sharpnessMeasure_def_zero, sharpnessEdgeSeq_zero]

@[simp, grind =] lemma sharpnessMeasure_succ (σ ε : ℝ) (n : ℕ) :
    sharpnessMeasure σ ε (n + 1) = sharpnessEdgeSeq σ ε (n + 1) + sharpnessEdgeSeq σ ε n := rfl

/-- Positivity of the vertex measure $\mu(n) > 0$ for all $n \in \mathbb{N}$. -/
theorem sharpnessMeasure_pos (σ ε : ℝ) (n : ℕ) : 0 < sharpnessMeasure σ ε n := by
  cases n with
  | zero => rw [sharpnessMeasure_zero]; norm_num
  | succ k =>
    rw [sharpnessMeasure_succ]
    exact add_pos (sharpnessEdgeSeq_pos σ ε (k + 1)) (sharpnessEdgeSeq_pos σ ε k)

/-- The nearest-neighbor edge weight `sharpnessWeight σ ε` is locally finite. -/
theorem isLocallyFiniteWeight_sharpnessWeight (σ ε : ℝ) :
    IsLocallyFiniteWeight (sharpnessWeight σ ε) := by
  rw [isLocallyFiniteWeight_iff]
  intro m
  refine ({m - 1, m + 1} : Finset ℕ).finite_toSet.subset fun n hn ↦ ?_
  by_contra hnot
  apply hn
  refine sharpnessWeight_of_ne σ ε ?_ ?_ <;> intro heq <;> apply hnot <;> simp <;> omega

/-- The nearest-neighbor edge weight `sharpnessWeight σ ε` satisfies `IsGraphWeight`. -/
theorem isGraphWeight_sharpnessWeight (σ ε : ℝ) :
    IsGraphWeight (sharpnessWeight σ ε) :=
  isGraphWeight_of_locallyFinite (sharpnessWeight_nonneg σ ε) (sharpnessWeight_symm σ ε)
    (sharpnessWeight_self σ ε) (isLocallyFiniteWeight_sharpnessWeight σ ε)

/-- Explicit neighbor finset at $0$: $\{y \in \mathbb{N} \mid y \sim 0\} = \{1\}$. -/
theorem neighborFinset_sharpnessWeight_zero (σ ε : ℝ)
    [(supportGraph (sharpnessWeight σ ε) (isGraphWeight_sharpnessWeight σ ε)).LocallyFinite] :
    (supportGraph (sharpnessWeight σ ε) (isGraphWeight_sharpnessWeight σ ε)).neighborFinset 0 =
      {1} := by
  ext n
  rw [SimpleGraph.mem_neighborFinset, supportGraph_adj, Finset.mem_singleton]
  constructor
  · intro h
    by_contra hne
    have h0 : sharpnessWeight σ ε 0 n = 0 :=
      sharpnessWeight_of_ne σ ε (by omega) (by omega)
    linarith
  · rintro rfl
    rw [sharpnessWeight_self_succ]
    exact sharpnessEdgeSeq_pos σ ε 0

/-- Explicit neighbor finset at $n + 1$:
$\{y \in \mathbb{N} \mid y \sim n + 1\} = \{n, n + 2\}$. -/
theorem neighborFinset_sharpnessWeight_succ (σ ε : ℝ) (n : ℕ)
    [(supportGraph (sharpnessWeight σ ε) (isGraphWeight_sharpnessWeight σ ε)).LocallyFinite] :
    (supportGraph (sharpnessWeight σ ε) (isGraphWeight_sharpnessWeight σ ε)).neighborFinset
        (n + 1) = {n, n + 2} := by
  ext k
  rw [SimpleGraph.mem_neighborFinset, supportGraph_adj, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have h0 : sharpnessWeight σ ε (n + 1) k = 0 :=
      sharpnessWeight_of_ne σ ε (by omega) (by omega)
    linarith
  · rintro (rfl | rfl)
    · rw [sharpnessWeight_succ_self]; exact sharpnessEdgeSeq_pos σ ε k
    · rw [sharpnessWeight_self_succ]; exact sharpnessEdgeSeq_pos σ ε (n + 1)

/-- The combinatorial support graph of `sharpnessWeight σ ε` on $\mathbb{N}$ is connected. -/
theorem connected_supportGraph_sharpnessWeight (σ ε : ℝ) :
    (supportGraph (sharpnessWeight σ ε) (isGraphWeight_sharpnessWeight σ ε)).Connected := by
  let G := supportGraph (sharpnessWeight σ ε) (isGraphWeight_sharpnessWeight σ ε)
  have hstep : ∀ k : ℕ, G.Adj k (k + 1) := fun k ↦ by
    rw [supportGraph_adj, sharpnessWeight_self_succ]
    exact sharpnessEdgeSeq_pos σ ε k
  have hreach0 : ∀ n : ℕ, G.Reachable 0 n := by
    intro n
    induction n with
    | zero => exact SimpleGraph.Reachable.refl 0
    | succ k ih => exact ih.trans (hstep k).reachable
  refine ⟨fun m n ↦ (hreach0 m).symm.trans (hreach0 n)⟩

/-- Nonlinearity weight $v(n) = 1$ for all $n \in \mathbb{N}$. -/
def sharpnessNonlinearWeight : ℕ → ℝ := fun _ ↦ 1

lemma sharpnessNonlinearWeight_def : sharpnessNonlinearWeight = fun _ ↦ 1 := rfl

@[simp, grind =] lemma sharpnessNonlinearWeight_apply (n : ℕ) :
    sharpnessNonlinearWeight n = 1 := rfl

/-- Potential $w(0) = -1 / n_0$ and
$w(n + 1) = -\frac{c_{n+1} - c_n}{(c_{n+1} + c_n)(n + 1 + n_0)}$. -/
noncomputable def sharpnessPotential (σ ε : ℝ) (n₀ : ℕ) : ℕ → ℝ
  | 0 => -1 / (n₀ : ℝ)
  | n + 1 =>
    -(sharpnessEdgeSeq σ ε (n + 1) - sharpnessEdgeSeq σ ε n) /
      ((sharpnessEdgeSeq σ ε (n + 1) + sharpnessEdgeSeq σ ε n) * ((n + 1 : ℝ) + n₀))

lemma sharpnessPotential_zero (σ ε : ℝ) (n₀ : ℕ) :
    sharpnessPotential σ ε n₀ 0 = -1 / (n₀ : ℝ) := rfl

lemma sharpnessPotential_succ (σ ε : ℝ) (n₀ n : ℕ) :
    sharpnessPotential σ ε n₀ (n + 1) =
      -(sharpnessEdgeSeq σ ε (n + 1) - sharpnessEdgeSeq σ ε n) /
        ((sharpnessEdgeSeq σ ε (n + 1) + sharpnessEdgeSeq σ ε n) * ((n + 1 : ℝ) + n₀)) := rfl

/-- Harmonic ground-state profile $H(n) = n + n_0$. -/
def sharpnessHarmonic (n₀ : ℕ) (n : ℕ) : ℝ := (n : ℝ) + n₀

lemma sharpnessHarmonic_def (n₀ n : ℕ) : sharpnessHarmonic n₀ n = (n : ℝ) + n₀ := rfl

/-- Strict positivity $H(n) > 0$ when $n_0 \ge 1$. -/
theorem sharpnessHarmonic_pos {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (n : ℕ) :
    0 < sharpnessHarmonic n₀ n := by
  rw [sharpnessHarmonic_def]
  have : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Ground-state harmonicity identity $\Delta H(n) + w(n) H(n) = 0$ for all $n \in \mathbb{N}$
when $n_0 \ge 1$. -/
theorem muLaplacian_sharpnessHarmonic_add_potential (σ ε : ℝ) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (n : ℕ) :
    muLaplacian (sharpnessWeight σ ε) (sharpnessMeasure σ ε) (sharpnessHarmonic n₀) n +
      sharpnessPotential σ ε n₀ n * sharpnessHarmonic n₀ n = 0 := by
  classical
  have : (supportGraph (sharpnessWeight σ ε) (isGraphWeight_sharpnessWeight σ ε)).LocallyFinite :=
    locallyFiniteSupportGraph (isGraphWeight_sharpnessWeight σ ε)
      (isLocallyFiniteWeight_sharpnessWeight σ ε)
  rw [muLaplacian_eq_sum_neighborFinset (isGraphWeight_sharpnessWeight σ ε)]
  cases n with
  | zero =>
    rw [neighborFinset_sharpnessWeight_zero, Finset.sum_singleton, sharpnessMeasure_zero,
      sharpnessWeight_self_succ, sharpnessEdgeSeq_zero, sharpnessPotential_zero,
      sharpnessHarmonic_def, sharpnessHarmonic_def]
    have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [Nat.cast_one, Nat.cast_zero, zero_add]
    field_simp [hn₀_pos.ne']
    ring
  | succ k =>
    rw [neighborFinset_sharpnessWeight_succ, Finset.sum_pair (by omega),
      sharpnessMeasure_succ, sharpnessWeight_succ_self, sharpnessWeight_self_succ,
      sharpnessPotential_succ, sharpnessHarmonic_def, sharpnessHarmonic_def,
      sharpnessHarmonic_def]
    have hsum_pos : 0 < sharpnessEdgeSeq σ ε (k + 1) + sharpnessEdgeSeq σ ε k :=
      add_pos (sharpnessEdgeSeq_pos σ ε (k + 1)) (sharpnessEdgeSeq_pos σ ε k)
    have hH_pos : (0 : ℝ) < (k + 1 : ℝ) + n₀ := by
      have : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    push_cast
    field_simp [hsum_pos.ne', hH_pos.ne']
    ring

/-- Explicit formula for the $H$-transformed edge weight
$\omega^H_{n, n+1} = (n + n_0)(n + 1 + n_0) c_n$. -/
theorem gstWeight_sharpnessWeight_self_succ (σ ε : ℝ) (n₀ n : ℕ) :
    gstWeight (sharpnessWeight σ ε) (sharpnessHarmonic n₀) n (n + 1) =
      ((n : ℝ) + n₀) * ((n : ℝ) + 1 + n₀) * sharpnessEdgeSeq σ ε n := by
  rw [gstWeight_def, sharpnessWeight_self_succ, sharpnessHarmonic_def, sharpnessHarmonic_def]
  push_cast
  ring

/-- Explicit formula for the $H$-transformed vertex measure at $0$:
$\mu_H(0) = n_0^2 c_0 = n_0^2$. -/
theorem gstMeasure_sharpnessMeasure_zero (σ ε : ℝ) (n₀ : ℕ) :
    gstMeasure (sharpnessMeasure σ ε) (sharpnessHarmonic n₀) 0 =
      (n₀ : ℝ) ^ 2 * sharpnessEdgeSeq σ ε 0 := by
  rw [gstMeasure_def, sharpnessMeasure_def_zero, sharpnessHarmonic_def]
  simp

/-- Explicit formula for the $H$-transformed vertex measure at $n + 1$:
$\mu_H(n + 1) = (n + 1 + n_0)^2 (c_{n+1} + c_n)$. -/
theorem gstMeasure_sharpnessMeasure_succ (σ ε : ℝ) (n₀ n : ℕ) :
    gstMeasure (sharpnessMeasure σ ε) (sharpnessHarmonic n₀) (n + 1) =
      ((n : ℝ) + 1 + n₀) ^ 2 * (sharpnessEdgeSeq σ ε (n + 1) + sharpnessEdgeSeq σ ε n) := by
  rw [gstMeasure_def, sharpnessMeasure_succ, sharpnessHarmonic_def]
  push_cast
  ring

end SharpnessGraph

/-! ### Cutoff Laplacian Estimate and Annular Escape -/

section CutoffAndEscape

/-- Cutoff family $\varphi_R(n) = \eta(n / R)$ for $R > 0$. -/
noncomputable def sharpnessCutoff (η : ℝ → ℝ) (R : ℝ) (n : ℕ) : ℝ := η ((n : ℝ) / R)

lemma sharpnessCutoff_def (η : ℝ → ℝ) (R : ℝ) (n : ℕ) :
    sharpnessCutoff η R n = η ((n : ℝ) / R) := rfl

/-- Annular set $E_R = \{n \in \mathbb{N} \mid R - 1 \le n \le 2R + 1\}$. -/
def sharpnessCapSet (R : ℝ) : Set ℕ := {n : ℕ | R - 1 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * R + 1}

lemma mem_sharpnessCapSet_iff {R : ℝ} {n : ℕ} :
    n ∈ sharpnessCapSet R ↔ R - 1 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * R + 1 := Iff.rfl

/-- Finset counterpart of `sharpnessCapSet R`. -/
noncomputable def sharpnessCapFinset (R : ℝ) : Finset ℕ :=
  by
    classical
    exact (Finset.range (Nat.floor (2 * R + 1) + 1)).filter
      fun n ↦ R - 1 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * R + 1

lemma mem_sharpnessCapFinset_iff {R : ℝ} {n : ℕ} :
    n ∈ sharpnessCapFinset R ↔ n ∈ sharpnessCapSet R := by
  classical
  rw [sharpnessCapFinset, Finset.mem_filter, Finset.mem_range, mem_sharpnessCapSet_iff]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_, h⟩
    have hn : n ≤ Nat.floor (2 * R + 1) :=
      Nat.le_floor (by exact_mod_cast h.2)
    omega

lemma sharpnessCapSet_eq_coe_finset (R : ℝ) :
    sharpnessCapSet R = (sharpnessCapFinset R : Set ℕ) := by
  ext n
  exact mem_sharpnessCapFinset_iff.symm

lemma finite_sharpnessCapSet (R : ℝ) : (sharpnessCapSet R).Finite := by
  rw [sharpnessCapSet_eq_coe_finset]
  exact (sharpnessCapFinset R).finite_toSet

/-- Values of `sharpnessCutoff η R` lie in $[0, 1]$ when $R > 0$ and $\eta([0, \infty)) \subseteq
[0, 1]$. -/
theorem sharpnessCutoff_mem_Icc {η : ℝ → ℝ} (hη_range : ∀ t, 0 ≤ t → η t ∈ Set.Icc (0 : ℝ) 1)
    {R : ℝ} (hR : 0 < R) (n : ℕ) :
    sharpnessCutoff η R n ∈ Set.Icc (0 : ℝ) 1 := by
  rw [sharpnessCutoff_def]
  exact hη_range _ (div_nonneg (Nat.cast_nonneg _) hR.le)

/-- For $R > 0$ and $\eta(t) = 0$ on $[2, \infty)$, the cutoff `sharpnessCutoff η R` has finite
support. -/
theorem finite_support_sharpnessCutoff {η : ℝ → ℝ} (hη_zero : ∀ t, 2 ≤ t → η t = 0)
    {R : ℝ} (hR : 0 < R) :
    (Function.support (sharpnessCutoff η R)).Finite := by
  refine (Finset.range (Nat.ceil (2 * R) + 1)).finite_toSet.subset fun n hn ↦ ?_
  rw [Function.mem_support, sharpnessCutoff_def] at hn
  have hlt : (n : ℝ) / R < 2 := by
    by_contra hle
    exact hn (hη_zero _ (not_lt.mp hle))
  have hnlt : (n : ℝ) < 2 * R := (div_lt_iff₀ hR).mp hlt
  have hceil : (n : ℝ) < (Nat.ceil (2 * R) : ℝ) := lt_of_lt_of_le hnlt (Nat.le_ceil _)
  have hnat : n < Nat.ceil (2 * R) := by exact_mod_cast hceil
  exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))

/-- Pointwise convergence $\lim_{R \to \infty} \varphi_R(n) = 1$ for every $n \in \mathbb{N}$
whenever $\eta = 1$ on $[0, 1]$. -/
theorem tendsto_sharpnessCutoff_atTop {η : ℝ → ℝ} (hη_one : ∀ t ∈ Set.Icc (0 : ℝ) 1, η t = 1)
    (n : ℕ) :
    Filter.Tendsto (fun R ↦ sharpnessCutoff η R n) Filter.atTop (nhds 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max ((n : ℝ)) 1)] with R hR
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hR
  have hRn : (n : ℝ) ≤ R := le_trans (le_max_left _ _) hR
  have hdiv : (n : ℝ) / R ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) (by linarith), (div_le_one (by linarith)).mpr hRn⟩
  exact (hη_one _ hdiv).symm

/-- Estimate of $\Delta_H \varphi_R(n)$ at $n \notin E_R$: it vanishes identically whenever
$R \ge 2$, $\eta = 1$ on $[0, 1]$, and $\eta = 0$ on $[2, \infty)$. -/
private lemma muHLaplacian_sharpnessCutoff_eq_zero_of_notMem {η : ℝ → ℝ}
    (hη_one : ∀ t ∈ Set.Icc (0 : ℝ) 1, η t = 1) (hη_zero : ∀ t, 2 ≤ t → η t = 0)
    (σ ε : ℝ) (n₀ : ℕ) {R : ℝ} (hR : 2 ≤ R) {n : ℕ} (hn : n ∉ sharpnessCapSet R) :
    muHLaplacian (sharpnessWeight σ ε) (sharpnessMeasure σ ε) (sharpnessHarmonic n₀)
      (sharpnessCutoff η R) n = 0 := by
  classical
  have : (supportGraph (sharpnessWeight σ ε) (isGraphWeight_sharpnessWeight σ ε)).LocallyFinite :=
    locallyFiniteSupportGraph (isGraphWeight_sharpnessWeight σ ε)
      (isLocallyFiniteWeight_sharpnessWeight σ ε)
  have hRpos : 0 < R := by linarith
  rw [mem_sharpnessCapSet_iff, not_and_or, not_le, not_le] at hn
  rw [muHLaplacian_eq_sum_neighborFinset (isGraphWeight_sharpnessWeight σ ε)]
  rcases hn with hlt | hgt
  · have heq1 : ∀ y : ℕ, y ≤ n + 1 → sharpnessCutoff η R y = 1 := fun y hy ↦ by
      rw [sharpnessCutoff_def]
      refine hη_one _ ⟨div_nonneg (Nat.cast_nonneg _) hRpos.le, (div_le_one hRpos).mpr ?_⟩
      have hyR : (y : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hy
      linarith
    have hsum0 : ∑ y ∈ (supportGraph (sharpnessWeight σ ε)
        (isGraphWeight_sharpnessWeight σ ε)).neighborFinset n,
        sharpnessWeight σ ε n y * sharpnessHarmonic n₀ n * sharpnessHarmonic n₀ y *
          (sharpnessCutoff η R y - sharpnessCutoff η R n) = 0 := by
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      rw [SimpleGraph.mem_neighborFinset, supportGraph_adj] at hy
      have hy_le : y ≤ n + 1 := by
        by_contra hbig
        have h0 : sharpnessWeight σ ε n y = 0 :=
          sharpnessWeight_of_ne σ ε (by omega) (by omega)
        linarith
      rw [heq1 y hy_le, heq1 n (by omega), sub_self, mul_zero]
    rw [hsum0, mul_zero]
  · have hge2 : ∀ y : ℕ, n ≤ y + 1 → sharpnessCutoff η R y = 0 := fun y hy ↦ by
      rw [sharpnessCutoff_def]
      refine hη_zero _ ((le_div_iff₀ hRpos).mpr ?_)
      have hyR : (n : ℝ) ≤ (y : ℝ) + 1 := by exact_mod_cast hy
      linarith
    have hsum0 : ∑ y ∈ (supportGraph (sharpnessWeight σ ε)
        (isGraphWeight_sharpnessWeight σ ε)).neighborFinset n,
        sharpnessWeight σ ε n y * sharpnessHarmonic n₀ n * sharpnessHarmonic n₀ y *
          (sharpnessCutoff η R y - sharpnessCutoff η R n) = 0 := by
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      rw [SimpleGraph.mem_neighborFinset, supportGraph_adj] at hy
      have hy_ge : n ≤ y + 1 := by
        by_contra hsmall
        have h0 : sharpnessWeight σ ε n y = 0 :=
          sharpnessWeight_of_ne σ ε (by omega) (by omega)
        linarith
      rw [hge2 y hy_ge, hge2 n (by omega), sub_self, mul_zero]
    rw [hsum0, mul_zero]

/-- Decomposition of $\Delta_H \varphi_R(n)$ at $n \ge 1$ into first and second difference terms. -/
private lemma muHLaplacian_sharpnessCutoff_succ_eq (η : ℝ → ℝ) (σ ε : ℝ) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (R : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    let α : ℝ := sharpnessEdgeSeq σ ε n /
      (sharpnessEdgeSeq σ ε n + sharpnessEdgeSeq σ ε (n - 1))
    let β : ℝ := sharpnessEdgeSeq σ ε (n - 1) /
      (sharpnessEdgeSeq σ ε n + sharpnessEdgeSeq σ ε (n - 1))
    let A : ℝ := α * (((n : ℝ) + 1 + n₀) / ((n : ℝ) + n₀))
    let B : ℝ := β * (((n : ℝ) - 1 + n₀) / ((n : ℝ) + n₀))
    muHLaplacian (sharpnessWeight σ ε) (sharpnessMeasure σ ε) (sharpnessHarmonic n₀)
      (sharpnessCutoff η R) n =
      A * (sharpnessCutoff η R (n + 1) - 2 * sharpnessCutoff η R n + sharpnessCutoff η R (n - 1)) +
        (A - B) * (sharpnessCutoff η R n - sharpnessCutoff η R (n - 1)) := by
  classical
  have : (supportGraph (sharpnessWeight σ ε) (isGraphWeight_sharpnessWeight σ ε)).LocallyFinite :=
    locallyFiniteSupportGraph (isGraphWeight_sharpnessWeight σ ε)
      (isLocallyFiniteWeight_sharpnessWeight σ ε)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [muHLaplacian_eq_sum_neighborFinset (isGraphWeight_sharpnessWeight σ ε),
    neighborFinset_sharpnessWeight_succ, Finset.sum_pair (by omega), sharpnessMeasure_succ,
    sharpnessWeight_succ_self, sharpnessWeight_self_succ]
  simp only [Nat.succ_sub_one, sharpnessHarmonic_def]
  have hsum_pos : 0 < sharpnessEdgeSeq σ ε (k + 1) + sharpnessEdgeSeq σ ε k :=
    add_pos (sharpnessEdgeSeq_pos σ ε (k + 1)) (sharpnessEdgeSeq_pos σ ε k)
  have hH_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + (n₀ : ℝ) := by
    have : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  push_cast
  field_simp [hsum_pos.ne', hH_pos.ne']
  ring

private lemma sharpnessCutoff_coeff_bounds {σ ε : ℝ} (hσ : 1 < σ) (hε : 0 < ε)
    {n₀ n : ℕ} (hn₀ : 1 ≤ n₀) (hn_ge_one : 1 ≤ n) :
    let α : ℝ := sharpnessEdgeSeq σ ε n /
      (sharpnessEdgeSeq σ ε n + sharpnessEdgeSeq σ ε (n - 1))
    let β : ℝ := sharpnessEdgeSeq σ ε (n - 1) /
      (sharpnessEdgeSeq σ ε n + sharpnessEdgeSeq σ ε (n - 1))
    let A : ℝ := α * (((n : ℝ) + 1 + n₀) / ((n : ℝ) + n₀))
    let B : ℝ := β * (((n : ℝ) - 1 + n₀) / ((n : ℝ) + n₀))
    0 ≤ A ∧ A ≤ 2 ∧ |A - B| ≤ sharpnessDim σ ε / (n : ℝ) := by
  let D : ℝ := sharpnessDim σ ε
  have hD_gt : 1 < D := one_lt_sharpnessDim hσ hε
  set α : ℝ := sharpnessEdgeSeq σ ε n /
    (sharpnessEdgeSeq σ ε n + sharpnessEdgeSeq σ ε (n - 1))
  set β : ℝ := sharpnessEdgeSeq σ ε (n - 1) /
    (sharpnessEdgeSeq σ ε n + sharpnessEdgeSeq σ ε (n - 1))
  set A : ℝ := α * (((n : ℝ) + 1 + n₀) / ((n : ℝ) + n₀))
  set B : ℝ := β * (((n : ℝ) - 1 + n₀) / ((n : ℝ) + n₀))
  have hcn_pos : 0 < sharpnessEdgeSeq σ ε n := sharpnessEdgeSeq_pos σ ε n
  have hcprev_pos : 0 < sharpnessEdgeSeq σ ε (n - 1) := sharpnessEdgeSeq_pos σ ε (n - 1)
  have hsum_pos : 0 < sharpnessEdgeSeq σ ε n + sharpnessEdgeSeq σ ε (n - 1) :=
    add_pos hcn_pos hcprev_pos
  have hα_nonneg : 0 ≤ α := div_nonneg hcn_pos.le hsum_pos.le
  have hα_le_one : α ≤ 1 := (div_le_one hsum_pos).mpr (by linarith)
  have hα_plus_β : α + β = 1 := by
    dsimp [α, β]
    field_simp [hsum_pos.ne']
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hH_pos : (0 : ℝ) < (n : ℝ) + (n₀ : ℝ) := by linarith
  have hA_nonneg : 0 ≤ A := mul_nonneg hα_nonneg (div_nonneg (by linarith) hH_pos.le)
  have hA_le_two : A ≤ 2 := by
    have hfrac_le : ((n : ℝ) + 1 + n₀) / ((n : ℝ) + n₀) ≤ 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_one
      rw [div_le_iff₀ hH_pos]
      linarith
    calc A = α * (((n : ℝ) + 1 + n₀) / ((n : ℝ) + n₀)) := rfl
      _ ≤ 1 * 2 := mul_le_mul hα_le_one hfrac_le (div_nonneg (by linarith) hH_pos.le) zero_le_one
      _ = 2 := one_mul 2
  have hAB_eq : A - B = (α - β) + 1 / ((n : ℝ) + n₀) := by
    dsimp [A, B]
    field_simp [hH_pos.ne']
    calc α * ((n : ℝ) + 1 + (n₀ : ℝ)) - β * ((n : ℝ) - 1 + (n₀ : ℝ))
        = (α - β) * ((n : ℝ) + (n₀ : ℝ)) + (α + β) := by ring
      _ = (α - β) * ((n : ℝ) + (n₀ : ℝ)) + 1 := by rw [hα_plus_β]
      _ = ((n : ℝ) + (n₀ : ℝ)) * (α - β) + 1 := by ring
  have hαβ_eq : |α - β| ≤ (D - 1) / (n : ℝ) := by
    dsimp [α, β]
    rw [← sub_div, abs_div, abs_of_pos hsum_pos]
    have h_pow := abs_rpow_add_one_sub_div_add_le (sub_pos.mpr hD_gt) hn_ge_one
    have hceq1 : sharpnessEdgeSeq σ ε n = ((n : ℝ) + 1) ^ (D - 1) := by rw [sharpnessEdgeSeq_def]
    have hceq0 : sharpnessEdgeSeq σ ε (n - 1) = (n : ℝ) ^ (D - 1) := by
      rw [sharpnessEdgeSeq_def, Nat.cast_sub hn_ge_one, Nat.cast_one, sub_add_cancel]
    rwa [hceq1, hceq0]
  have hAB_le : |A - B| ≤ D / (n : ℝ) := by
    rw [hAB_eq]
    have h_inv_le : 1 / ((n : ℝ) + n₀) ≤ 1 / (n : ℝ) :=
      one_div_le_one_div_of_le hn_pos (by linarith)
    have h1 : |α - β + 1 / ((n : ℝ) + n₀)| ≤ |α - β| + |1 / ((n : ℝ) + n₀)| := abs_add_le _ _
    have h2 : |1 / ((n : ℝ) + n₀)| = 1 / ((n : ℝ) + n₀) := abs_of_pos (one_div_pos.mpr hH_pos)
    calc |α - β + 1 / ((n : ℝ) + n₀)|
        ≤ |α - β| + 1 / ((n : ℝ) + n₀) := by linarith
      _ ≤ (D - 1) / (n : ℝ) + 1 / (n : ℝ) := by linarith
      _ = D / (n : ℝ) := by ring
  exact ⟨hA_nonneg, hA_le_two, hAB_le⟩

/-- When $\sigma > 1$, $\varepsilon > 0$, and $n_0 \ge 1$, for any $\eta \in C^2([0, \infty))$
with $\eta = 1$ on $[0, 1]$ and $\eta = 0$ on $[2, \infty)$, there exists $C > 0$ such that
$(-\Delta_H \varphi_R)^+(n) \le \frac{C}{R^2} \mathbf{1}_{E_R}(n)$ for all $R \ge 2$ and
$n \in \mathbb{N}$. -/
theorem exists_posPart_neg_muHLaplacian_sharpnessCutoff_le {σ ε : ℝ} (hσ : 1 < σ) (hε : 0 < ε)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {η : ℝ → ℝ}
    (hη_cd : ContDiffOn ℝ 2 η (Set.Ici 0))
    (hη_one : ∀ t ∈ Set.Icc (0 : ℝ) 1, η t = 1)
    (hη_zero : ∀ t, 2 ≤ t → η t = 0) :
    ∃ C > 0, ∀ R ≥ (2 : ℝ), ∀ n : ℕ,
      posPart (-muHLaplacian (sharpnessWeight σ ε) (sharpnessMeasure σ ε)
        (sharpnessHarmonic n₀) (sharpnessCutoff η R) n) ≤
        (C / R ^ 2) * (sharpnessCapSet R).indicator (fun _ ↦ (1 : ℝ)) n := by
  obtain ⟨M₁, hM₁, M₂, hM₂, hd1, hd2⟩ := exists_deriv_bounds_of_contDiffOn_Ici hη_cd hη_one hη_zero
  let D : ℝ := sharpnessDim σ ε
  have hD_gt : 1 < D := one_lt_sharpnessDim hσ hε
  have hD_pos : 0 < D := by linarith
  let C : ℝ := 2 * M₂ + 2 * D * M₁
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun R hR n ↦ ?_⟩
  by_cases hnE : n ∈ sharpnessCapSet R
  · have hRpos : 0 < R := by linarith
    have hn_ge_one : 1 ≤ n := by
      have hR1 : (1 : ℝ) ≤ (n : ℝ) := by linarith [(mem_sharpnessCapSet_iff.mp hnE).1]
      exact_mod_cast hR1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge_halfR : R / 2 ≤ (n : ℝ) := by
      linarith [(mem_sharpnessCapSet_iff.mp hnE).1]
    have hΔ := muHLaplacian_sharpnessCutoff_succ_eq η σ ε hn₀ R n hn_ge_one
    dsimp only at hΔ
    set α : ℝ := sharpnessEdgeSeq σ ε n /
      (sharpnessEdgeSeq σ ε n + sharpnessEdgeSeq σ ε (n - 1))
    set β : ℝ := sharpnessEdgeSeq σ ε (n - 1) /
      (sharpnessEdgeSeq σ ε n + sharpnessEdgeSeq σ ε (n - 1))
    set A : ℝ := α * (((n : ℝ) + 1 + n₀) / ((n : ℝ) + n₀))
    set B : ℝ := β * (((n : ℝ) - 1 + n₀) / ((n : ℝ) + n₀))
    obtain ⟨hA_nonneg, hA_le_two, hAB_le⟩ := sharpnessCutoff_coeff_bounds hσ hε hn₀ hn_ge_one
    have hd_first : |sharpnessCutoff η R n - sharpnessCutoff η R (n - 1)| ≤ M₁ * (1 / R) := by
      rw [sharpnessCutoff_def, sharpnessCutoff_def]
      have h_le := hd1 ((n - 1 : ℕ) / R) (div_nonneg (Nat.cast_nonneg _) hRpos.le)
        ((n : ℝ) / R) (div_nonneg (Nat.cast_nonneg _) hRpos.le)
      have hsub : |(n : ℝ) / R - ((n - 1 : ℕ) : ℝ) / R| = 1 / R := by
        rw [Nat.cast_sub hn_ge_one, Nat.cast_one]
        have hdiff : (n : ℝ) / R - ((n : ℝ) - 1) / R = 1 / R := by ring
        rw [hdiff, abs_of_pos (one_div_pos.mpr hRpos)]
      rwa [hsub] at h_le
    have hd_second :
        |sharpnessCutoff η R (n + 1) - 2 * sharpnessCutoff η R n + sharpnessCutoff η R (n - 1)| ≤
          M₂ * (1 / R) ^ 2 := by
      rw [sharpnessCutoff_def, sharpnessCutoff_def, sharpnessCutoff_def]
      have hadd : ((n + 1 : ℕ) : ℝ) / R = (n : ℝ) / R + 1 / R := by push_cast; ring
      have hsub : ((n - 1 : ℕ) : ℝ) / R = (n : ℝ) / R - 1 / R := by
        rw [Nat.cast_sub hn_ge_one, Nat.cast_one]; ring
      rw [hadd, hsub]
      have hle_R : 1 / R ≤ (n : ℝ) / R := div_le_div_of_nonneg_right
        (by exact_mod_cast hn_ge_one) hRpos.le
      exact hd2 ((n : ℝ) / R) (1 / R) (one_div_nonneg.mpr hRpos.le) hle_R
    have hΔ_abs : |muHLaplacian (sharpnessWeight σ ε) (sharpnessMeasure σ ε)
        (sharpnessHarmonic n₀) (sharpnessCutoff η R) n| ≤ C / R ^ 2 := by
      rw [hΔ]
      have htri : |A * (sharpnessCutoff η R (n + 1) - 2 * sharpnessCutoff η R n +
          sharpnessCutoff η R (n - 1)) +
          (A - B) * (sharpnessCutoff η R n - sharpnessCutoff η R (n - 1))| ≤
          |A| * |sharpnessCutoff η R (n + 1) - 2 * sharpnessCutoff η R n +
            sharpnessCutoff η R (n - 1)| +
          |A - B| * |sharpnessCutoff η R n - sharpnessCutoff η R (n - 1)| := by
        rw [← abs_mul A, ← abs_mul (A - B)]
        exact abs_add_le _ _
      have hterm1 : |A| * |sharpnessCutoff η R (n + 1) - 2 * sharpnessCutoff η R n +
          sharpnessCutoff η R (n - 1)| ≤ (2 * M₂) / R ^ 2 := by
        rw [abs_of_nonneg hA_nonneg]
        calc A * |sharpnessCutoff η R (n + 1) - 2 * sharpnessCutoff η R n +
              sharpnessCutoff η R (n - 1)|
            ≤ 2 * (M₂ * (1 / R) ^ 2) := mul_le_mul hA_le_two hd_second (abs_nonneg _) zero_le_two
          _ = (2 * M₂) / R ^ 2 := by ring
      have hterm2 : |A - B| * |sharpnessCutoff η R n - sharpnessCutoff η R (n - 1)| ≤
          (2 * D * M₁) / R ^ 2 := by
        have hDn : D / (n : ℝ) ≤ (2 * D) / R := by
          rw [div_le_div_iff₀ hn_pos hRpos]
          nlinarith [hn_ge_halfR, hD_pos]
        calc |A - B| * |sharpnessCutoff η R n - sharpnessCutoff η R (n - 1)|
            ≤ (D / (n : ℝ)) * (M₁ * (1 / R)) :=
              mul_le_mul hAB_le hd_first (abs_nonneg _) (div_nonneg hD_pos.le hn_pos.le)
          _ ≤ ((2 * D) / R) * (M₁ * (1 / R)) :=
              mul_le_mul_of_nonneg_right hDn (mul_nonneg hM₁.le (one_div_nonneg.mpr hRpos.le))
          _ = (2 * D * M₁) / R ^ 2 := by ring
      linarith [htri, hterm1, hterm2, show (2 * M₂) / R ^ 2 + (2 * D * M₁) / R ^ 2 = C / R ^ 2 by
        dsimp [C]; ring]
    have hposPart : posPart (-muHLaplacian (sharpnessWeight σ ε) (sharpnessMeasure σ ε)
        (sharpnessHarmonic n₀) (sharpnessCutoff η R) n) ≤ C / R ^ 2 :=
      posPart_le_iff.mpr ⟨(neg_le_abs _).trans hΔ_abs, div_nonneg hC_pos.le (sq_nonneg R)⟩
    rw [Set.indicator_of_mem hnE, mul_one]
    exact hposPart
  · rw [Set.indicator_of_notMem hnE, mul_zero,
      muHLaplacian_sharpnessCutoff_eq_zero_of_notMem hη_one hη_zero σ ε n₀ hR hnE,
      neg_zero, posPart_zero]

/-- Specialization of `exists_posPart_neg_muHLaplacian_sharpnessCutoff_le` to the explicit
globally $C^2$ cutoff `quinticCutoff`. -/
theorem exists_posPart_neg_muHLaplacian_quinticCutoff_le {σ ε : ℝ} (hσ : 1 < σ) (hε : 0 < ε)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    ∃ C > 0, ∀ R ≥ (2 : ℝ), ∀ n : ℕ,
      posPart (-muHLaplacian (sharpnessWeight σ ε) (sharpnessMeasure σ ε)
        (sharpnessHarmonic n₀) (sharpnessCutoff quinticCutoff R) n) ≤
        (C / R ^ 2) * (sharpnessCapSet R).indicator (fun _ ↦ (1 : ℝ)) n :=
  exists_posPart_neg_muHLaplacian_sharpnessCutoff_le hσ hε hn₀ contDiffOn_quinticCutoff_Ici
    (fun _ ht ↦ quinticCutoff_of_le_one ht.2) (fun _ ht ↦ quinticCutoff_of_two_le ht)

/-- For every finite set $K \subseteq \mathbb{N}$, there exists $R_K > 0$ such that the annular
set `sharpnessCapSet R` is disjoint from $K$ for all $R \ge R_K$. -/
theorem escapesToInfinity_sharpnessCapSet (K : Set ℕ) (hK : K.Finite) :
    ∃ R_K > (0 : ℝ), ∀ R ≥ R_K, sharpnessCapSet R ∩ K = ∅ := by
  by_cases hne : K = ∅
  · subst hne
    exact ⟨1, zero_lt_one, fun _ _ ↦ Set.inter_empty _⟩
  · have hne' : hK.toFinset.Nonempty := Set.Finite.toFinset_nonempty hK |>.mpr
      (Set.nonempty_iff_ne_empty.mpr hne)
    let N_K : ℕ := hK.toFinset.max' hne'
    refine ⟨(N_K : ℝ) + 2, by positivity, fun R hR ↦ ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro n ⟨hnE, hnK⟩
    have hn_le : n ≤ N_K := hK.toFinset.le_max' n (hK.mem_toFinset.mpr hnK)
    have hn_le_R : (n : ℝ) ≤ (N_K : ℝ) := by exact_mod_cast hn_le
    linarith [(mem_sharpnessCapSet_iff.mp hnE).1]

end CutoffAndEscape

end Papers.arxiv_2606_19650
