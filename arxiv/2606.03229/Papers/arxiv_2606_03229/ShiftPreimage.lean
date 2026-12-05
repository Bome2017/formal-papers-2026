module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Pratsiovytyi, O. P. Makarchuk, S. P.
   Ratushniak, "An analogue of the Gauss-Kuzmin problem for continued A2-fractions",
   arXiv:2606.03229 (v1), https://arxiv.org/abs/2606.03229. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03229.Cylinders

/-!
# Left Shift Preimages and Segment Preimage Measures

Formalization of Sections 1 and 2 of Pratsiovytyi, Makarchuk, and Ratushniak
(`arXiv:2606.03229v1`):

- **Section 1**: Preimages $T^{-n}(S) = \{x \in I : T^n(x) \in S\}$ of open and closed intervals
  under the left shift operator $T(x) = 1/x - a_1(x)$, including the two-branch decomposition of
  $T^{-1}((\alpha, \beta))$ (Lemma 1), the $2^n$-interval decomposition of $T^{-n}((u, v))$
  (Lemma 2), and the set-difference identity $T^{-n}([\alpha, \beta]) = T^{-n}([1/2, \beta])
  \setminus T^{-n}([1/2, \alpha))$ (Corollary 3).
- **Section 2**: The scaled preimage measure
  $F_n(\alpha, \beta) = 2\lambda(T^{-n}([\alpha, \beta]))$,
  its explicit rational series formula (Eq. (5)), the two-branch recurrence
  $F_{n+1}(\alpha, \beta) = F_n(\frac{1}{1/2 + \beta}, \frac{1}{1/2 + \alpha}) +
  F_n(\frac{1}{1 + \beta}, \frac{1}{1 + \alpha})$ (Lemma 4 / `lema1`), the difference identity
  $F_n(\alpha, \beta) = F_n(1/2, \beta) - F_n(1/2, \alpha)$ (Corollary 5), and the sharp uniform
  bounds for $n \ge 2$ (Theorem 6 / `lema2`).

## Main declarations

- `a2ShiftPreimage`, `a2SublevelSet`, `a2StrictSublevelSet`: preimage sets $T^{-n}(S)$ and
  sublevel sets $E_n(x) = \{u \in I : T^n(u) \le x\}$.
- `a2ShiftPreimage_one_Ioo`, `a2ShiftPreimage_one_Ioo_disjoint_and_touch`: Lemma 1.
- `a2ShiftPreimage_Ioo`, `pairwiseDisjoint_a2ShiftPreimageOpenBranch`: Lemma 2.
- `a2ShiftPreimage_Icc_eq_diff`: Corollary 3.
- `a2PreimageMeasure`, `a2PreimageMeasure_eq_sum`: Eq. (5) for $F_n(\alpha, \beta)$.
- `a2PreimageMeasure_succ`: Lemma 4 (`lema1`).
- `a2PreimageMeasure_eq_sub`: Corollary 5.
- `a2PreimageMeasure_bounds`: Theorem 6 (`lema2`) for $n \ge 2$.

## Source correspondence

- `PMR_2026.tex`, Introduction (line 165), Section 1 (lines
  190–236), and Section 2 (lines 237–330).

## Formalization Notes

- In `PMR_2026.tex` (line 275, Theorem `lema2`), the bounds on $F_n(\alpha, \beta)$ require
  $n \ge 2$ because the proof relies on $q_n / q_{n-1} \in [5/6, 3]$ (line 301). At $n = 0$,
  $F_0(\alpha, \beta) = 2(\beta - \alpha)$ violates the lower bound near $\alpha = \beta = 1/2$;
  at $n = 1$, $F_1(\alpha, \beta)$ violates the lower bound near $\alpha = \beta = 1$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2606_03229

/-! ### Section 1: Preimages Under the Left Shift Operator $T^n$ -/

/-- Preimage $T^{-n}(S) = \{x \in I : T^n(x) \in S\}$ of a set `S : Set ℝ` under the $n$-fold
left shift operator on $I = [1/2, 1]$. -/
def a2ShiftPreimage (n : ℕ) (S : Set ℝ) : Set ℝ :=
  {x ∈ a2UnitInterval | a2Shift^[n] x ∈ S}

/-- Definitional unfolding of `a2ShiftPreimage`. -/
theorem a2ShiftPreimage_def (n : ℕ) (S : Set ℝ) :
    a2ShiftPreimage n S = {x ∈ a2UnitInterval | a2Shift^[n] x ∈ S} := rfl

/-- Membership characterization for `a2ShiftPreimage`. -/
theorem a2ShiftPreimage_iff {n : ℕ} {S : Set ℝ} {x : ℝ} :
    x ∈ a2ShiftPreimage n S ↔ x ∈ a2UnitInterval ∧ a2Shift^[n] x ∈ S := Iff.rfl

/-- Sublevel set $E_n(x) = \{u \in I : T^n(u) \le x\}$ (line 165 & line 193 of
`PMR_2026.tex`). -/
def a2SublevelSet (n : ℕ) (x : ℝ) : Set ℝ :=
  {u ∈ a2UnitInterval | a2Shift^[n] u ≤ x}

/-- Definitional unfolding of `a2SublevelSet`. -/
theorem a2SublevelSet_def (n : ℕ) (x : ℝ) :
    a2SublevelSet n x = {u ∈ a2UnitInterval | a2Shift^[n] u ≤ x} := rfl

/-- Membership characterization for `a2SublevelSet`. -/
theorem a2SublevelSet_iff {n : ℕ} {x u : ℝ} :
    u ∈ a2SublevelSet n x ↔ u ∈ a2UnitInterval ∧ a2Shift^[n] u ≤ x := Iff.rfl

/-- Strict sublevel set $\{u \in I : T^n(u) < x\}$ (Abstract, line 132 of `PMR_2026.tex`). -/
def a2StrictSublevelSet (n : ℕ) (x : ℝ) : Set ℝ :=
  {u ∈ a2UnitInterval | a2Shift^[n] u < x}

/-- Definitional unfolding of `a2StrictSublevelSet`. -/
theorem a2StrictSublevelSet_def (n : ℕ) (x : ℝ) :
    a2StrictSublevelSet n x = {u ∈ a2UnitInterval | a2Shift^[n] u < x} := rfl

/-- Membership characterization for `a2StrictSublevelSet`. -/
theorem a2StrictSublevelSet_iff {n : ℕ} {x u : ℝ} :
    u ∈ a2StrictSublevelSet n x ↔ u ∈ a2UnitInterval ∧ a2Shift^[n] u < x := Iff.rfl

/-- For every $x \in I$, $E_n(x)$ coincides with $T^{-n}([1/2, x])$ (line 193 of
`PMR_2026.tex`). -/
theorem a2SublevelSet_eq_a2ShiftPreimage (n : ℕ) {x : ℝ} (_hx : x ∈ a2UnitInterval) :
    a2SublevelSet n x = a2ShiftPreimage n (Icc (1 / 2) x) := by
  ext u
  simp only [a2SublevelSet, a2ShiftPreimage, mem_ofPred_eq, mem_Icc]
  refine ⟨fun ⟨hu, hle⟩ ↦ ⟨hu, (iterate_a2Shift_mem_a2UnitInterval n hu).1, hle⟩, ?_⟩
  rintro ⟨hu, _, hle⟩
  exact ⟨hu, hle⟩

/-- Composition property $T^{-(n + m)}(S) = T^{-n}(T^{-m}(S))$ on $I$. -/
theorem a2ShiftPreimage_add (n m : ℕ) (S : Set ℝ) :
    a2ShiftPreimage (n + m) S = a2ShiftPreimage n (a2ShiftPreimage m S) := by
  ext x
  simp only [a2ShiftPreimage, mem_ofPred_eq]
  rw [Nat.add_comm, Function.iterate_add_apply]
  refine ⟨fun ⟨hx, hmem⟩ ↦ ⟨hx, iterate_a2Shift_mem_a2UnitInterval n hx, hmem⟩, ?_⟩
  rintro ⟨hx, _, hmem⟩
  exact ⟨hx, hmem⟩

/-- Monotonicity of `a2ShiftPreimage n` with respect to set inclusion. -/
theorem a2ShiftPreimage_mono (n : ℕ) {S T : Set ℝ} (hST : S ⊆ T) :
    a2ShiftPreimage n S ⊆ a2ShiftPreimage n T :=
  fun _ ⟨hx, hmem⟩ ↦ ⟨hx, hST hmem⟩

/-- Preimage of a union under `a2ShiftPreimage n`. -/
theorem a2ShiftPreimage_iUnion {ι : Type*} (n : ℕ) (S : ι → Set ℝ) :
    a2ShiftPreimage n (⋃ i, S i) = ⋃ i, a2ShiftPreimage n (S i) := by
  ext x
  simp [a2ShiftPreimage]

/-- Preimage of a set difference under `a2ShiftPreimage n`. -/
theorem a2ShiftPreimage_diff (n : ℕ) (S T : Set ℝ) :
    a2ShiftPreimage n (S \ T) = a2ShiftPreimage n S \ a2ShiftPreimage n T := by
  ext x
  simp only [a2ShiftPreimage, mem_ofPred_eq, Set.mem_sdiff]
  tauto

/-- Measurability of `a2Shift`. -/
theorem measurable_a2Shift : Measurable a2Shift := by
  have hdig : Measurable (fun x : ℝ ↦ a2Digit (a2GreedyDigit x)) := by
    have hset : MeasurableSet {x : ℝ | x ≤ (2 / 3 : ℝ)} := measurableSet_Iic
    have hfun : (fun x : ℝ ↦ a2Digit (a2GreedyDigit x)) =
        {x : ℝ | x ≤ (2 / 3 : ℝ)}.indicator (fun _ ↦ (1 : ℝ)) +
          {x : ℝ | x ≤ (2 / 3 : ℝ)}ᶜ.indicator (fun _ ↦ (1 / 2 : ℝ)) := by
      ext x
      simp only [a2GreedyDigit_def, a2Digit_def, Pi.add_apply, indicator, mem_ofPred_eq,
        mem_compl_iff, decide_eq_true_eq]
      split_ifs <;> ring
    rw [hfun]
    exact (measurable_const.indicator hset).add (measurable_const.indicator hset.compl)
  have hshift : a2Shift = (fun x : ℝ ↦ 1 / x) - (fun x : ℝ ↦ a2Digit (a2GreedyDigit x)) := by
    ext x
    simp only [Pi.sub_apply, a2Shift_def]
  rw [hshift]
  exact (measurable_const.div measurable_id).sub hdig

/-- Measurability of `a2Shift^[n]`. -/
theorem measurable_iterate_a2Shift (n : ℕ) : Measurable (a2Shift^[n]) :=
  measurable_a2Shift.iterate n

/-- Measurability of `a2ShiftPreimage n S` whenever `S` is measurable. -/
theorem measurableSet_a2ShiftPreimage (n : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet (a2ShiftPreimage n S) :=
  measurableSet_Icc.inter ((measurable_iterate_a2Shift n) hS)

/-- **Lemma 1** (lines 198–200 of `PMR_2026.tex`):
The preimage of $(\alpha, \beta) \subseteq I$ under $T$ consists of the two open intervals
$\left(\frac{1}{1 + \beta}, \frac{1}{1 + \alpha}\right)$ and
$\left(\frac{1}{1/2 + \beta}, \frac{1}{1/2 + \alpha}\right)$. -/
theorem a2ShiftPreimage_one_Ioo {α β : ℝ} (hα : 1 / 2 ≤ α) (hβ : β ≤ 1) (hαβ : α < β) :
    a2ShiftPreimage 1 (Ioo α β) =
      Ioo (1 / (1 + β)) (1 / (1 + α)) ∪ Ioo (1 / (1 / 2 + β)) (1 / (1 / 2 + α)) := by
  ext x
  simp only [a2ShiftPreimage, Function.iterate_one, mem_ofPred_eq, a2UnitInterval_iff,
    mem_Ioo, mem_union]
  constructor
  · rintro ⟨⟨hx1, hx2⟩, hlo, hhi⟩
    have hx_pos : 0 < x := by linarith
    have hmul : x * x⁻¹ = 1 := mul_inv_cancel₀ hx_pos.ne'
    have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx_pos
    rw [a2Shift_def, a2GreedyDigit_def] at hlo hhi
    by_cases hx23 : x ≤ 2 / 3
    · simp only [decide_eq_true_eq.mpr hx23, a2Digit_true, one_div] at hlo hhi
      left
      refine ⟨?_, ?_⟩
      · rw [div_lt_iff₀ (by linarith)]
        nlinarith
      · rw [lt_div_iff₀ (by linarith)]
        nlinarith
    · push Not at hx23
      simp only [decide_eq_false_iff_not.mpr (not_le.mpr hx23), a2Digit_false, one_div] at hlo hhi
      right
      refine ⟨?_, ?_⟩
      · rw [div_lt_iff₀ (by linarith)]
        nlinarith
      · rw [lt_div_iff₀ (by linarith)]
        nlinarith
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hx1 : 1 / 2 ≤ x := by
        have : (1 / 2 : ℝ) ≤ 1 / (1 + β) := by
          rw [one_div_le_one_div (by norm_num) (by linarith)]
          linarith
        linarith
      have hx23 : x ≤ 2 / 3 := by
        have : 1 / (1 + α) ≤ 2 / 3 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
        linarith
      have hx_pos : 0 < x := by linarith
      have hmul : x * x⁻¹ = 1 := mul_inv_cancel₀ hx_pos.ne'
      have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx_pos
      refine ⟨⟨hx1, by linarith⟩, ?_⟩
      rw [a2Shift_def, a2GreedyDigit_def, decide_eq_true_eq.mpr hx23, a2Digit_true, one_div]
      rw [div_lt_iff₀ (by linarith)] at h1
      rw [lt_div_iff₀ (by linarith)] at h2
      constructor <;> nlinarith
    · have hx23 : ¬ (x ≤ 2 / 3) := by
        have : 2 / 3 ≤ 1 / (1 / 2 + β) := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith)]
          linarith
        linarith
      have hx2 : x ≤ 1 := by
        have : 1 / (1 / 2 + α) ≤ 1 := by
          rw [div_le_one (by linarith)]
          linarith
        linarith
      have hx_pos : 0 < x := by linarith
      have hmul : x * x⁻¹ = 1 := mul_inv_cancel₀ hx_pos.ne'
      have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx_pos
      refine ⟨⟨by linarith, hx2⟩, ?_⟩
      rw [a2Shift_def, a2GreedyDigit_def, decide_eq_false_iff_not.mpr hx23, a2Digit_false, one_div]
      rw [div_lt_iff₀ (by linarith)] at h1
      rw [lt_div_iff₀ (by linarith)] at h2
      constructor <;> nlinarith

/-- Second assertion of **Lemma 1** (lines 199, 209–210 of `PMR_2026.tex`):
The two intervals in $T^{-1}((\alpha, \beta))$ are disjoint and touch (share an endpoint)
if and only if $\alpha = 1/2$ and $\beta = 1$. -/
theorem a2ShiftPreimage_one_Ioo_disjoint_and_touch {α β : ℝ} (hα : 1 / 2 ≤ α) (hβ : β ≤ 1)
    (_hαβ : α < β) :
    Disjoint (Ioo (1 / (1 + β)) (1 / (1 + α))) (Ioo (1 / (1 / 2 + β)) (1 / (1 / 2 + α))) ∧
      1 / (1 + α) ≤ 1 / (1 / 2 + β) ∧
      (1 / (1 + α) = 1 / (1 / 2 + β) ↔ α = 1 / 2 ∧ β = 1) := by
  have hle : 1 / (1 + α) ≤ 1 / (1 / 2 + β) := by
    rw [one_div_le_one_div (by linarith) (by linarith)]
    linarith
  refine ⟨?_, hle, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, hx2.1]
  · rw [div_eq_div_iff (by linarith) (by linarith)]
    constructor
    · intro heq
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩
      norm_num

/-- Closed rank-$n$ preimage interval $[[0; \alpha_1, \dots, \alpha_n, \alpha^{-1}],
[0; \alpha_1, \dots, \alpha_n, \beta^{-1}]]^*$ (Eq. (5), line 248 of `PMR_2026.tex`). -/
noncomputable def a2PreimageBranch {n : ℕ} (w : Fin n → Bool) (α β : ℝ) : Set ℝ :=
  symmIcc (finContFract (a2Word w ++ [α⁻¹])) (finContFract (a2Word w ++ [β⁻¹]))

/-- Open rank-$n$ preimage interval $([0; \alpha_1, \dots, \alpha_n, u^{-1}],
[0; \alpha_1, \dots, \alpha_n, v^{-1}])^*$ (Eq. (3), line 215 of `PMR_2026.tex`). -/
noncomputable def a2PreimageOpenBranch {n : ℕ} (w : Fin n → Bool) (u v : ℝ) : Set ℝ :=
  symmIoo (finContFract (a2Word w ++ [u⁻¹])) (finContFract (a2Word w ++ [v⁻¹]))

/-- Closed and open rank-$n$ preimage branches have equal Lebesgue measure. -/
theorem volume_real_a2PreimageOpenBranch_eq {n : ℕ} (w : Fin n → Bool) (u v : ℝ) :
    volume.real (a2PreimageOpenBranch w u v) = volume.real (a2PreimageBranch w u v) := by
  rw [a2PreimageOpenBranch, a2PreimageBranch, volume_real_symmIoo, volume_real_symmIcc]

/-- Exact length formula for `a2PreimageBranch w α β` when `1 / 2 ≤ α ≤ β ≤ 1`:
$\lambda([[0; \alpha_1, \dots, \alpha_n, \alpha^{-1}],
[0; \alpha_1, \dots, \alpha_n, \beta^{-1}]]^*) =
\frac{\beta - \alpha}{(q_n + \alpha q_{n-1})(q_n + \beta q_{n-1})}$. -/
theorem volume_real_a2PreimageBranch {n : ℕ} (w : Fin n → Bool) {α β : ℝ}
    (hα : 1 / 2 ≤ α) (hαβ : α ≤ β) :
    volume.real (a2PreimageBranch w α β) =
      (β - α) / ((a2Den (a2Word w) + α * a2PrevDen (a2Word w)) *
        (a2Den (a2Word w) + β * a2PrevDen (a2Word w))) := by
  have hw : ∀ a ∈ a2Word w, 0 < a := fun a ha ↦ pos_mem_a2Word w ha
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := by linarith
  have hq : 0 < a2Den (a2Word w) := a2Den_pos hw
  have hqp : 0 ≤ a2PrevDen (a2Word w) := a2PrevDen_nonneg hw
  have hd1 : 0 < a2Den (a2Word w) + α * a2PrevDen (a2Word w) := by positivity
  have hd2 : 0 < a2Den (a2Word w) + β * a2PrevDen (a2Word w) := by positivity
  rw [a2PreimageBranch, volume_real_symmIcc, abs_sub_comm,
    finContFract_append_inv_sub hw hα_pos hβ_pos,
    abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (sub_nonneg.mpr hαβ), abs_of_pos (mul_pos hd1 hd2)]

/-- `finContFract (a2Word w ++ [γ⁻¹])` belongs to `a2Cylinder w` (and hence to $I$) for every
$\gamma \in [1/2, 1]$. -/
theorem finContFract_append_inv_mem_a2Cylinder {n : ℕ} (w : Fin n → Bool) {γ : ℝ}
    (hγ : γ ∈ a2UnitInterval) :
    finContFract (a2Word w ++ [γ⁻¹]) ∈ a2Cylinder w := by
  have hw : ∀ a ∈ a2Word w, 0 < a := fun a ha ↦ pos_mem_a2Word w ha
  have hγ_pos : 0 < γ := by linarith [hγ.1]
  rw [a2Cylinder_iff]
  refine ⟨a2Prepend w (a2GreedySeq γ), fun i ↦ a2Prepend_castAdd w (a2GreedySeq γ) i, ?_⟩
  rw [infA2Value_a2Prepend w (a2GreedySeq γ), infA2Value_a2GreedySeq hγ,
    finContFract_append_inv hw hγ_pos]

/-- Endpoints of `a2PreimageBranch w α β` lie in $I = [1/2, 1]$ and are distinct when
`1 / 2 ≤ α < β ≤ 1`. -/
theorem a2PreimageBranch_endpoints_mem {n : ℕ} (w : Fin n → Bool) {α β : ℝ}
    (hα : 1 / 2 ≤ α) (hβ : β ≤ 1) (hαβ : α < β) :
    finContFract (a2Word w ++ [α⁻¹]) ∈ a2UnitInterval ∧
      finContFract (a2Word w ++ [β⁻¹]) ∈ a2UnitInterval ∧
      finContFract (a2Word w ++ [α⁻¹]) ≠ finContFract (a2Word w ++ [β⁻¹]) := by
  have hw : ∀ a ∈ a2Word w, 0 < a := fun a ha ↦ pos_mem_a2Word w ha
  have hq : 0 < a2Den (a2Word w) := a2Den_pos hw
  have hqp : 0 ≤ a2PrevDen (a2Word w) := a2PrevDen_nonneg hw
  have hsub_cyl : a2Cylinder w ⊆ a2UnitInterval := by
    intro x hx
    rw [a2Cylinder_iff] at hx
    rcases hx with ⟨σ, _, rfl⟩
    exact infA2Value_mem_a2UnitInterval σ
  refine ⟨hsub_cyl (finContFract_append_inv_mem_a2Cylinder w ⟨hα, by linarith⟩),
    hsub_cyl (finContFract_append_inv_mem_a2Cylinder w ⟨by linarith, hβ⟩), ?_⟩
  intro heq
  have hsub :=
    finContFract_append_inv_sub hw (by linarith : (0 : ℝ) < α) (by linarith : (0 : ℝ) < β)
  rw [heq, sub_self] at hsub
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := by linarith
  have hd1 : 0 < a2Den (a2Word w) + α * a2PrevDen (a2Word w) := by
    linarith [mul_nonneg hα_pos.le hqp]
  have hd2 : 0 < a2Den (a2Word w) + β * a2PrevDen (a2Word w) := by
    linarith [mul_nonneg hβ_pos.le hqp]
  have hnum : (-1 : ℝ) ^ ((a2Word w).length + 1) * (β - α) = 0 :=
    (div_eq_zero_iff.mp hsub.symm).resolve_right (mul_pos hd1 hd2).ne'
  rcases mul_eq_zero.mp hnum with hpow | hdiff
  · exact absurd hpow (pow_ne_zero _ (by norm_num))
  · linarith

/-- Every point of `a2PreimageOpenBranch w u v` lies strictly inside `a2Cylinder w`. -/
theorem a2PreimageOpenBranch_subset_open_cylinder {n : ℕ} (w : Fin n → Bool) {u v : ℝ}
    (hu : 1 / 2 ≤ u) (hv : v ≤ 1) (huv : u < v) :
    a2PreimageOpenBranch w u v ⊆
      symmIoo (finContFract (a2Word w ++ [1])) (finContFract (a2Word w ++ [2])) := by
  have hw : ∀ a ∈ a2Word w, 0 < a := fun a ha ↦ pos_mem_a2Word w ha
  have hq : 0 < a2Den (a2Word w) := a2Den_pos hw
  have hqp : 0 ≤ a2PrevDen (a2Word w) := a2PrevDen_nonneg hw
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have hlist1 : a2Word w ++ [1] = a2Word w ++ [(1 : ℝ)⁻¹] := by norm_num
  have hlist2 : a2Word w ++ [2] = a2Word w ++ [(1 / 2 : ℝ)⁻¹] := by norm_num
  set f : ℝ → ℝ := fun γ ↦ finContFract (a2Word w ++ [γ⁻¹])
  have hdiff : ∀ {x y : ℝ}, 0 < x → 0 < y →
      f x - f y = (-1 : ℝ) ^ (n + 1) * (y - x) /
        ((a2Den (a2Word w) + x * a2PrevDen (a2Word w)) *
          (a2Den (a2Word w) + y * a2PrevDen (a2Word w))) := by
    intro x y hx hy
    have h := finContFract_append_inv_sub hw hx hy
    rwa [a2Word_length] at h
  intro x hx
  simp only [a2PreimageOpenBranch, symmIoo_iff] at hx ⊢
  rw [hlist1, hlist2]
  rcases Nat.even_or_odd n with he | ho
  · have hpow : (-1 : ℝ) ^ (n + 1) = -1 := by rw [pow_succ, he.neg_one_pow]; ring
    have hmono : ∀ {a b : ℝ}, 0 < a → a ≤ b → f a ≤ f b := by
      intro a b ha hab
      rw [← sub_nonneg, hdiff (by linarith) ha, hpow]
      have hd1 : 0 < a2Den (a2Word w) + b * a2PrevDen (a2Word w) := by
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ b) hqp]
      have hd2 : 0 < a2Den (a2Word w) + a * a2PrevDen (a2Word w) := by
        linarith [mul_nonneg ha.le hqp]
      exact div_nonneg (by linarith) (mul_pos hd1 hd2).le
    have hlt : f u < f v := by
      rw [← sub_pos, hdiff hv_pos hu_pos, hpow]
      have hd1 : 0 < a2Den (a2Word w) + v * a2PrevDen (a2Word w) := by
        linarith [mul_nonneg hv_pos.le hqp]
      have hd2 : 0 < a2Den (a2Word w) + u * a2PrevDen (a2Word w) := by
        linarith [mul_nonneg hu_pos.le hqp]
      exact div_pos (by linarith) (mul_pos hd1 hd2)
    have h12 : f (1 / 2) ≤ f 1 := hmono (by norm_num) (by norm_num)
    have hfu : f (1 / 2) ≤ f u := hmono (by norm_num) hu
    have hfv : f v ≤ f 1 := hmono hv_pos hv
    change min (f 1) (f (1 / 2)) < x ∧ x < max (f 1) (f (1 / 2))
    rw [min_eq_right h12, max_eq_left h12]
    change min (f u) (f v) < x ∧ x < max (f u) (f v) at hx
    rw [min_eq_left hlt.le, max_eq_right hlt.le] at hx
    exact ⟨lt_of_le_of_lt hfu hx.1, lt_of_lt_of_le hx.2 hfv⟩
  · have hpow : (-1 : ℝ) ^ (n + 1) = 1 := by rw [pow_succ, ho.neg_one_pow]; ring
    have hanti : ∀ {a b : ℝ}, 0 < a → a ≤ b → f b ≤ f a := by
      intro a b ha hab
      rw [← sub_nonneg, hdiff ha (by linarith), hpow]
      have hd1 : 0 < a2Den (a2Word w) + a * a2PrevDen (a2Word w) := by
        linarith [mul_nonneg ha.le hqp]
      have hd2 : 0 < a2Den (a2Word w) + b * a2PrevDen (a2Word w) := by
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ b) hqp]
      exact div_nonneg (by linarith) (mul_pos hd1 hd2).le
    have hlt : f v < f u := by
      rw [← sub_pos, hdiff hu_pos hv_pos, hpow]
      have hd1 : 0 < a2Den (a2Word w) + u * a2PrevDen (a2Word w) := by
        linarith [mul_nonneg hu_pos.le hqp]
      have hd2 : 0 < a2Den (a2Word w) + v * a2PrevDen (a2Word w) := by
        linarith [mul_nonneg hv_pos.le hqp]
      exact div_pos (by linarith) (mul_pos hd1 hd2)
    have h12 : f 1 ≤ f (1 / 2) := hanti (by norm_num) (by norm_num)
    have hfv : f 1 ≤ f v := hanti hv_pos hv
    have hfu : f u ≤ f (1 / 2) := hanti (by norm_num) hu
    change min (f 1) (f (1 / 2)) < x ∧ x < max (f 1) (f (1 / 2))
    rw [min_eq_left h12, max_eq_right h12]
    change min (f u) (f v) < x ∧ x < max (f u) (f v) at hx
    rw [min_eq_right hlt.le, max_eq_left hlt.le] at hx
    exact ⟨lt_of_le_of_lt hfv hx.1, lt_of_lt_of_le hx.2 hfu⟩

/-- Open interiors of distinct rank-$n$ cylinders are disjoint. -/
theorem disjoint_open_a2Cylinder {n : ℕ} {w₁ w₂ : Fin n → Bool} (hne : w₁ ≠ w₂) :
    Disjoint (symmIoo (finContFract (a2Word w₁ ++ [1])) (finContFract (a2Word w₁ ++ [2])))
      (symmIoo (finContFract (a2Word w₂ ++ [1])) (finContFract (a2Word w₂ ++ [2]))) := by
  induction n with
  | zero =>
    exact absurd (Subsingleton.elim w₁ w₂) hne
  | succ k ih =>
    have hcons : ∀ (w : Fin (k + 1) → Bool),
        symmIoo (finContFract (a2Word w ++ [1])) (finContFract (a2Word w ++ [2])) ⊆
          (fun y ↦ 1 / (a2Digit (w 0) + y)) ''
            symmIoo (finContFract (a2Word (Fin.tail w) ++ [1]))
              (finContFract (a2Word (Fin.tail w) ++ [2])) := by
      intro w x hx
      rw [a2Word_succ_cons, List.cons_append, List.cons_append, finContFract_cons,
        finContFract_cons] at hx
      set a := finContFract (a2Word (Fin.tail w) ++ [1])
      set b := finContFract (a2Word (Fin.tail w) ++ [2])
      have hlist1 : a2Word (Fin.tail w) ++ [1] = a2Word (Fin.tail w) ++ [(1 : ℝ)⁻¹] := by norm_num
      have hlist2 : a2Word (Fin.tail w) ++ [2] = a2Word (Fin.tail w) ++ [(1 / 2 : ℝ)⁻¹] := by
        norm_num
      have ha : a ∈ a2UnitInterval := by
        change finContFract (a2Word (Fin.tail w) ++ [1]) ∈ a2UnitInterval
        rw [hlist1]
        exact (a2PreimageBranch_endpoints_mem (Fin.tail w)
          (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2) le_rfl (by norm_num)).2.1
      have hb : b ∈ a2UnitInterval := by
        change finContFract (a2Word (Fin.tail w) ++ [2]) ∈ a2UnitInterval
        rw [hlist2]
        exact (a2PreimageBranch_endpoints_mem (Fin.tail w)
          (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2) le_rfl (by norm_num)).1
      have hd_pos : 0 < a2Digit (w 0) := a2Digit_pos (w 0)
      have hab_ne : a ≠ b := by
        change finContFract (a2Word (Fin.tail w) ++ [1]) ≠
          finContFract (a2Word (Fin.tail w) ++ [2])
        rw [hlist1, hlist2]
        exact (a2PreimageBranch_endpoints_mem (Fin.tail w)
          (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2) le_rfl (by norm_num)).2.2.symm
      rw [symmIoo_iff] at hx
      rcases lt_trichotomy a b with hlt | heq | hgt
      · have hrev : 1 / (a2Digit (w 0) + b) < 1 / (a2Digit (w 0) + a) := by
          rw [one_div_lt_one_div (by linarith [hb.1]) (by linarith [ha.1])]
          linarith
        rw [min_eq_right hrev.le, max_eq_left hrev.le] at hx
        have hx_pos : 0 < x := lt_trans (div_pos zero_lt_one (by linarith [hb.1])) hx.1
        have hmul : x * x⁻¹ = 1 := mul_inv_cancel₀ hx_pos.ne'
        rw [div_lt_iff₀ (by linarith [hb.1])] at hx
        rw [lt_div_iff₀ (by linarith [ha.1])] at hx
        refine ⟨x⁻¹ - a2Digit (w 0), ?_, ?_⟩
        · rw [symmIoo_iff, min_eq_left hlt.le, max_eq_right hlt.le]
          constructor <;> nlinarith
        · dsimp
          have hadd : a2Digit (w 0) + (x⁻¹ - a2Digit (w 0)) = x⁻¹ := by ring
          rw [hadd, one_div, inv_inv]
      · exact absurd heq hab_ne
      · have hrev : 1 / (a2Digit (w 0) + a) < 1 / (a2Digit (w 0) + b) := by
          rw [one_div_lt_one_div (by linarith [ha.1]) (by linarith [hb.1])]
          linarith
        rw [min_eq_left hrev.le, max_eq_right hrev.le] at hx
        have hx_pos : 0 < x := lt_trans (div_pos zero_lt_one (by linarith [ha.1])) hx.1
        have hmul : x * x⁻¹ = 1 := mul_inv_cancel₀ hx_pos.ne'
        rw [div_lt_iff₀ (by linarith [ha.1])] at hx
        rw [lt_div_iff₀ (by linarith [hb.1])] at hx
        refine ⟨x⁻¹ - a2Digit (w 0), ?_, ?_⟩
        · rw [symmIoo_iff, min_eq_right hgt.le, max_eq_left hgt.le]
          constructor <;> nlinarith
        · dsimp
          have hadd : a2Digit (w 0) + (x⁻¹ - a2Digit (w 0)) = x⁻¹ := by ring
          rw [hadd, one_div, inv_inv]
    by_cases h0 : w₁ 0 = w₂ 0
    · have htail : Fin.tail w₁ ≠ Fin.tail w₂ := by
        intro ht
        apply hne
        ext i
        refine Fin.cases h0 (fun j ↦ ?_) i
        exact congr_fun ht j
      refine Disjoint.mono (hcons w₁) (hcons w₂) ?_
      rw [Set.disjoint_left]
      rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
      dsimp at heq
      have hsub_mem : ∀ (v : Fin k → Bool) {y : ℝ},
          y ∈ symmIoo (finContFract (a2Word v ++ [1])) (finContFract (a2Word v ++ [2])) →
          y ∈ a2UnitInterval := by
        intro v y hy
        have hsub : symmIoo (finContFract (a2Word v ++ [1]))
            (finContFract (a2Word v ++ [2])) ⊆ a2Cylinder v := by
          rw [a2Cylinder_eq_symmIcc]
          exact Ioo_subset_Icc_self
        have hy_cyl := hsub hy
        rw [a2Cylinder_iff] at hy_cyl
        rcases hy_cyl with ⟨σ, _, rfl⟩
        exact infA2Value_mem_a2UnitInterval σ
      have hy1_mem := hsub_mem (Fin.tail w₁) hy₁
      have hy2_mem := hsub_mem (Fin.tail w₂) hy₂
      rw [h0] at heq
      have hden1 : a2Digit (w₂ 0) + y₁ ≠ 0 := by linarith [a2Digit_pos (w₂ 0), hy1_mem.1]
      have hden2 : a2Digit (w₂ 0) + y₂ ≠ 0 := by linarith [a2Digit_pos (w₂ 0), hy2_mem.1]
      have hy_eq : y₁ = y₂ := by
        have hinv := (div_eq_div_iff hden1 hden2).mp heq.symm
        linarith
      subst hy_eq
      exact Set.disjoint_left.mp (ih htail) hy₁ hy₂
    · have hhalf_subset : ∀ (w : Fin (k + 1) → Bool),
          symmIoo (finContFract (a2Word w ++ [1])) (finContFract (a2Word w ++ [2])) ⊆
            if w 0 then Ioo (1 / 2) (2 / 3) else Ioo (2 / 3) 1 := by
        intro w
        have hclosed : symmIcc (finContFract (a2Word w ++ [1])) (finContFract (a2Word w ++ [2])) ⊆
            if w 0 then Icc (1 / 2) (2 / 3) else Icc (2 / 3) 1 := by
          rw [← a2Cylinder_eq_symmIcc]
          intro x hx
          rw [a2Cylinder_iff] at hx
          rcases hx with ⟨σ, hσ, rfl⟩
          rw [infA2Value_succ σ]
          have htail_mem := infA2Value_mem_a2UnitInterval (fun m ↦ σ (m + 1))
          have hw0 : σ 0 = w 0 := hσ 0
          rw [hw0]
          cases hw : w 0
          · simp only [Bool.false_eq_true, ↓reduceIte, a2Digit_false, mem_Icc]
            refine ⟨?_, ?_⟩
            · rw [div_le_div_iff₀ (by norm_num) (by linarith [htail_mem.1])]
              linarith [htail_mem.2]
            · rw [div_le_one (by linarith [htail_mem.1])]
              linarith [htail_mem.1]
          · simp only [↓reduceIte, a2Digit_true, mem_Icc]
            refine ⟨?_, ?_⟩
            · rw [div_le_div_iff₀ (by norm_num) (by linarith [htail_mem.1])]
              linarith [htail_mem.2]
            · rw [div_le_div_iff₀ (by linarith [htail_mem.1]) (by norm_num)]
              linarith [htail_mem.1]
        intro x hx
        rw [symmIoo_iff] at hx
        have hlo_mem := hclosed (show min (finContFract (a2Word w ++ [1]))
            (finContFract (a2Word w ++ [2])) ∈ symmIcc _ _ from
          ⟨le_rfl, min_le_max⟩)
        have hhi_mem := hclosed (show max (finContFract (a2Word w ++ [1]))
            (finContFract (a2Word w ++ [2])) ∈ symmIcc _ _ from
          ⟨min_le_max, le_rfl⟩)
        cases hw : w 0 <;> rw [hw] at hlo_mem hhi_mem <;> simp only [Bool.false_eq_true,
          ↓reduceIte, mem_Icc, mem_Ioo] at hlo_mem hhi_mem ⊢
        · exact ⟨lt_of_le_of_lt hlo_mem.1 hx.1, lt_of_lt_of_le hx.2 hhi_mem.2⟩
        · exact ⟨lt_of_le_of_lt hlo_mem.1 hx.1, lt_of_lt_of_le hx.2 hhi_mem.2⟩
      refine Disjoint.mono (hhalf_subset w₁) (hhalf_subset w₂) ?_
      cases hw1 : w₁ 0 <;> cases hw2 : w₂ 0
      · exact absurd (hw1.trans hw2.symm) h0
      · simp only [Bool.false_eq_true, ↓reduceIte, Set.disjoint_left, mem_Ioo]
        intro x hx1 hx2
        linarith [hx1.1, hx2.2]
      · simp only [Bool.false_eq_true, ↓reduceIte, Set.disjoint_left, mem_Ioo]
        intro x hx1 hx2
        linarith [hx1.2, hx2.1]
      · exact absurd (hw1.trans hw2.symm) h0

/-- Pairwise disjointness of the $2^n$ open preimage intervals in **Lemma 2** (line 217 of
`PMR_2026.tex`). -/
theorem pairwiseDisjoint_a2ShiftPreimageOpenBranch (n : ℕ) {u v : ℝ}
    (hu : 1 / 2 ≤ u) (hv : v ≤ 1) (huv : u < v) :
    (Set.univ : Set (Fin n → Bool)).PairwiseDisjoint (fun w ↦ a2PreimageOpenBranch w u v) := by
  intro w₁ _ w₂ _ hne
  exact Disjoint.mono
    (a2PreimageOpenBranch_subset_open_cylinder w₁ hu hv huv)
    (a2PreimageOpenBranch_subset_open_cylinder w₂ hu hv huv)
    (disjoint_open_a2Cylinder hne)

/-- **Lemma 2** (lines 212–218 of `PMR_2026.tex`):
The preimage of an open interval $(u, v) \subseteq I$ under $T^n$ is the union of the $2^n$
pairwise disjoint open intervals
$([0; \alpha_1, \dots, \alpha_n, u^{-1}], [0; \alpha_1, \dots, \alpha_n, v^{-1}])^*$
indexed by $(\alpha_1, \dots, \alpha_n) \in A_2^n$. -/
theorem a2ShiftPreimage_Ioo (n : ℕ) {u v : ℝ} (hu : 1 / 2 ≤ u) (hv : v ≤ 1) (huv : u < v) :
    a2ShiftPreimage n (Ioo u v) = ⋃ w : Fin n → Bool, a2PreimageOpenBranch w u v := by
  induction n generalizing u v with
  | zero =>
    ext x
    have hw0 : ∀ w : Fin 0 → Bool, a2Word w = [] := fun w ↦ a2Word_zero w
    have hu_inv : finContFract [u⁻¹] = u := by
      rw [finContFract_cons, finContFract_nil]
      simp
    have hv_inv : finContFract [v⁻¹] = v := by
      rw [finContFract_cons, finContFract_nil]
      simp
    simp only [a2ShiftPreimage, Function.iterate_zero, id_eq, mem_ofPred_eq, a2UnitInterval_iff,
      mem_Ioo, mem_iUnion, a2PreimageOpenBranch, hw0, List.nil_append, hu_inv, hv_inv,
      symmIoo_iff, min_eq_left huv.le, max_eq_right huv.le]
    refine ⟨fun ⟨_, h⟩ ↦ ⟨default, h⟩, ?_⟩
    rintro ⟨_, h1, h2⟩
    exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩
  | succ k ih =>
    conv_lhs =>
      rw [show k + 1 = 1 + k from Nat.add_comm k 1, a2ShiftPreimage_add 1 k, ih hu hv huv,
        a2ShiftPreimage_iUnion]
    have hstep : ∀ w : Fin k → Bool,
        a2ShiftPreimage 1 (a2PreimageOpenBranch w u v) =
          a2PreimageOpenBranch (Fin.cons true w) u v ∪
            a2PreimageOpenBranch (Fin.cons false w) u v := by
      intro w
      set a := finContFract (a2Word w ++ [u⁻¹])
      set b := finContFract (a2Word w ++ [v⁻¹])
      obtain ⟨ha_mem, hb_mem, hab_ne⟩ := a2PreimageBranch_endpoints_mem w hu hv huv
      set α := min a b
      set β := max a b
      have hα_ge : 1 / 2 ≤ α := le_min ha_mem.1 hb_mem.1
      have hβ_le : β ≤ 1 := max_le ha_mem.2 hb_mem.2
      have hαβ : α < β := by
        change min a b < max a b
        rcases lt_or_gt_of_ne hab_ne with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact hlt
        · rw [min_eq_right hgt.le, max_eq_left hgt.le]; exact hgt
      change a2ShiftPreimage 1 (Ioo α β) = _
      rw [a2ShiftPreimage_one_Ioo hα_ge hβ_le hαβ]
      have hcons_true : a2PreimageOpenBranch (Fin.cons true w) u v =
          Ioo (1 / (1 + β)) (1 / (1 + α)) := by
        simp only [a2PreimageOpenBranch, a2Word_succ_cons, List.cons_append, finContFract_cons,
          symmIoo_def]
        change Set.Ioo (min (1 / (1 + a)) (1 / (1 + b))) (max (1 / (1 + a)) (1 / (1 + b))) =
          Ioo (1 / (1 + max a b)) (1 / (1 + min a b))
        rcases le_total a b with hle | hge
        · have hrev : 1 / (1 + b) ≤ 1 / (1 + a) := by
            rw [one_div_le_one_div (by linarith [hb_mem.1]) (by linarith [ha_mem.1])]
            linarith
          rw [min_eq_right hrev, max_eq_left hrev, max_eq_right hle, min_eq_left hle]
        · have hrev : 1 / (1 + a) ≤ 1 / (1 + b) := by
            rw [one_div_le_one_div (by linarith [ha_mem.1]) (by linarith [hb_mem.1])]
            linarith
          rw [min_eq_left hrev, max_eq_right hrev, max_eq_left hge, min_eq_right hge]
      have hcons_false : a2PreimageOpenBranch (Fin.cons false w) u v =
          Ioo (1 / (1 / 2 + β)) (1 / (1 / 2 + α)) := by
        simp only [a2PreimageOpenBranch, a2Word_succ_cons, List.cons_append, finContFract_cons,
          symmIoo_def]
        change Set.Ioo (min (1 / (1 / 2 + a)) (1 / (1 / 2 + b)))
            (max (1 / (1 / 2 + a)) (1 / (1 / 2 + b))) =
          Ioo (1 / (1 / 2 + max a b)) (1 / (1 / 2 + min a b))
        rcases le_total a b with hle | hge
        · have hrev : 1 / (1 / 2 + b) ≤ 1 / (1 / 2 + a) := by
            rw [one_div_le_one_div (by linarith [hb_mem.1]) (by linarith [ha_mem.1])]
            linarith
          rw [min_eq_right hrev, max_eq_left hrev, max_eq_right hle, min_eq_left hle]
        · have hrev : 1 / (1 / 2 + a) ≤ 1 / (1 / 2 + b) := by
            rw [one_div_le_one_div (by linarith [ha_mem.1]) (by linarith [hb_mem.1])]
            linarith
          rw [min_eq_left hrev, max_eq_right hrev, max_eq_left hge, min_eq_right hge]
      rw [hcons_true, hcons_false]
    ext x
    simp only [mem_iUnion, hstep, mem_union]
    constructor
    · rintro ⟨w, htrue | hfalse⟩
      · exact ⟨(Fin.cons true w : Fin (k + 1) → Bool), htrue⟩
      · exact ⟨(Fin.cons false w : Fin (k + 1) → Bool), hfalse⟩
    · rintro ⟨v', hv'⟩
      refine ⟨(Fin.tail v' : Fin k → Bool), ?_⟩
      have hdecomp : Fin.cons (v' 0) (Fin.tail v') = v' := Fin.cons_self_tail v'
      cases hb0 : v' 0
      · right
        have hv'' : v' = Fin.cons false (Fin.tail v') := by
          conv_lhs => rw [← hdecomp, hb0]
        rwa [← hv'']
      · left
        have hv'' : v' = Fin.cons true (Fin.tail v') := by
          conv_lhs => rw [← hdecomp, hb0]
        rwa [← hv'']

/-- **Corollary 3** (lines 224–228 of `PMR_2026.tex`):
For every closed interval $[\alpha, \beta] \subseteq [1/2, 1]$ and every $n \in \mathbb{N}$,
$T^{-n}([\alpha, \beta]) = T^{-n}([1/2, \beta]) \setminus T^{-n}([1/2, \alpha))$. -/
theorem a2ShiftPreimage_Icc_eq_diff (n : ℕ) {α β : ℝ} (hα : 1 / 2 ≤ α) (_hαβ : α ≤ β) :
    a2ShiftPreimage n (Icc α β) =
      a2ShiftPreimage n (Icc (1 / 2) β) \ a2ShiftPreimage n (Ico (1 / 2) α) := by
  have hset : Icc α β = Icc (1 / 2) β \ Ico (1 / 2) α := by
    ext y
    simp only [mem_Icc, Set.mem_sdiff, mem_Ico]
    constructor
    · intro hy
      exact ⟨⟨hα.trans hy.1, hy.2⟩, fun h ↦ not_lt_of_ge hy.1 h.2⟩
    · rintro ⟨⟨hy1, hy2⟩, hnot⟩
      refine ⟨?_, hy2⟩
      by_contra hlt
      push Not at hlt
      exact hnot ⟨hy1, hlt⟩
  rw [hset, a2ShiftPreimage_diff]

/-! ### Section 2: Measure of the Set of Preimages of Segments -/

/-- Scaled Lebesgue measure $F_n(\alpha, \beta) = 2\lambda(T^{-n}([\alpha, \beta]))$ of the
$n$-th preimage of $[\alpha, \beta] \subseteq I$ (line 238 of `PMR_2026.tex`). -/
noncomputable def a2PreimageMeasure (n : ℕ) (α β : ℝ) : ℝ :=
  2 * volume.real (a2ShiftPreimage n (Icc α β))

/-- Finiteness of the preimage $T^{-n}(\{y\})$ of any singleton $\{y\} \subseteq \mathbb{R}$. -/
theorem finite_a2ShiftPreimage_singleton (n : ℕ) (y : ℝ) :
    (a2ShiftPreimage n {y}).Finite := by
  induction n generalizing y with
  | zero =>
    refine (Set.finite_singleton y).subset ?_
    intro x hx
    simpa [a2ShiftPreimage] using hx.2
  | succ k ih =>
    have hadd : k + 1 = 1 + k := Nat.add_comm k 1
    rw [hadd, a2ShiftPreimage_add 1 k]
    have heq : a2ShiftPreimage 1 (a2ShiftPreimage k {y}) =
        ⋃ z ∈ a2ShiftPreimage k {y}, a2ShiftPreimage 1 {z} := by
      ext x
      simp only [a2ShiftPreimage, Function.iterate_one, mem_ofPred_eq, mem_iUnion, exists_prop]
      exact ⟨fun ⟨hx, ha, hk⟩ ↦ ⟨a2Shift x, ⟨ha, hk⟩, hx, rfl⟩,
        fun ⟨z, ⟨hz, hk⟩, hx, hxz⟩ ↦ ⟨hx, hxz ▸ hz, hxz ▸ hk⟩⟩
    rw [heq]
    refine (ih y).biUnion fun z _ ↦ ?_
    refine (Set.Finite.insert (1 / (1 + z)) (Set.finite_singleton (1 / (1 / 2 + z)))).subset ?_
    intro x ⟨hx, hTx⟩
    simp only [Function.iterate_one, mem_singleton_iff] at hTx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hmul : x * x⁻¹ = 1 := mul_inv_cancel₀ hx_pos.ne'
    simp only [mem_insert_iff, mem_singleton_iff]
    rw [a2Shift_def, a2GreedyDigit_def] at hTx
    by_cases hx23 : x ≤ 2 / 3
    · simp only [decide_eq_true_eq.mpr hx23, a2Digit_true] at hTx
      left
      have h1 : x * (1 + z) = 1 := by
        calc x * (1 + z) = x * (1 + (1 / x - 1)) := by rw [hTx]
          _ = x * x⁻¹ := by simp [one_div]
          _ = 1 := hmul
      exact eq_one_div_of_mul_eq_one_left h1
    · simp only [decide_eq_false_iff_not.mpr hx23, a2Digit_false] at hTx
      right
      have h1 : x * (1 / 2 + z) = 1 := by
        calc x * (1 / 2 + z) = x * (1 / 2 + (1 / x - 1 / 2)) := by rw [hTx]
          _ = x * x⁻¹ := by simp [one_div]
          _ = 1 := hmul
      exact eq_one_div_of_mul_eq_one_left h1

/-- Adding a measure-zero set on the right does not change `volume`. -/
private theorem measure_union_null_right' {A B : Set ℝ} (hB : volume B = 0) :
    volume (A ∪ B) = volume A :=
  le_antisymm ((measure_union_le A B).trans (by simp [hB])) (measure_mono subset_union_left)

/-- Removing finitely many boundary points does not change `volume.real (a2ShiftPreimage n _)`. -/
theorem volume_real_a2ShiftPreimage_Icc_eq_Ioo (n : ℕ) {α β : ℝ} (hαβ : α < β) :
    volume.real (a2ShiftPreimage n (Icc α β)) = volume.real (a2ShiftPreimage n (Ioo α β)) := by
  have hsplit : a2ShiftPreimage n (Icc α β) =
      a2ShiftPreimage n (Ioo α β) ∪ (a2ShiftPreimage n {α} ∪ a2ShiftPreimage n {β}) := by
    ext x
    simp only [a2ShiftPreimage, mem_ofPred_eq, mem_Icc, mem_Ioo, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hx, h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | h1'
      · exact Or.inr (Or.inl ⟨hx, rfl⟩)
      · rcases eq_or_lt_of_le h2 with rfl | h2'
        · exact Or.inr (Or.inr ⟨hx, rfl⟩)
        · exact Or.inl ⟨hx, h1', h2'⟩
    · rintro (⟨hx, h1, h2⟩ | ⟨hx, rfl⟩ | ⟨hx, rfl⟩)
      · exact ⟨hx, h1.le, h2.le⟩
      · exact ⟨hx, le_rfl, hαβ.le⟩
      · exact ⟨hx, hαβ.le, le_rfl⟩
  have hnull : volume (a2ShiftPreimage n {α} ∪ a2ShiftPreimage n {β}) = 0 :=
    measure_union_null ((finite_a2ShiftPreimage_singleton n α).measure_zero volume)
      ((finite_a2ShiftPreimage_singleton n β).measure_zero volume)
  rw [hsplit, measureReal_def, measure_union_null_right' hnull, ← measureReal_def]

/-- Half-open and closed preimage measures from $1/2$ to $\alpha$ coincide. -/
theorem volume_real_a2ShiftPreimage_Ico_eq_Icc (n : ℕ) {α : ℝ} (hα : 1 / 2 ≤ α) :
    volume.real (a2ShiftPreimage n (Ico (1 / 2) α)) =
      volume.real (a2ShiftPreimage n (Icc (1 / 2) α)) := by
  have hsplit : a2ShiftPreimage n (Icc (1 / 2) α) =
      a2ShiftPreimage n (Ico (1 / 2) α) ∪ a2ShiftPreimage n {α} := by
    ext x
    simp only [a2ShiftPreimage, mem_ofPred_eq, mem_Icc, mem_Ico, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hx, h1, h2⟩
      rcases eq_or_lt_of_le h2 with rfl | h2'
      · exact Or.inr ⟨hx, rfl⟩
      · exact Or.inl ⟨hx, h1, h2'⟩
    · rintro (⟨hx, h1, h2⟩ | ⟨hx, rfl⟩)
      · exact ⟨hx, h1, h2.le⟩
      · exact ⟨hx, hα, le_rfl⟩
  have hnull : volume (a2ShiftPreimage n {α}) = 0 :=
    (finite_a2ShiftPreimage_singleton n α).measure_zero volume
  conv_rhs =>
    rw [hsplit, measureReal_def, measure_union_null_right' hnull, ← measureReal_def]

/-- **Equation (5)** (line 248 of `PMR_2026.tex`):
Explicit rational series representation of $F_n(\alpha, \beta)$ for $[\alpha, \beta] \subseteq I$:
$F_n(\alpha, \beta) = \sum_{(\alpha_1, \dots, \alpha_n) \in A_2^n}
\frac{2(\beta - \alpha)}{(q_n + \alpha q_{n-1})(q_n + \beta q_{n-1})}$. -/
theorem a2PreimageMeasure_eq_sum (n : ℕ) {α β : ℝ} (hα : 1 / 2 ≤ α) (hβ : β ≤ 1) (hαβ : α ≤ β) :
    a2PreimageMeasure n α β =
      ∑ u : Fin n → Bool,
        2 * (β - α) / ((a2Den (a2Word u) + α * a2PrevDen (a2Word u)) *
          (a2Den (a2Word u) + β * a2PrevDen (a2Word u))) := by
  rcases eq_or_lt_of_le hαβ with rfl | hlt
  · simp only [a2PreimageMeasure, Icc_self, sub_self, mul_zero, zero_div, Finset.sum_const_zero]
    rw [measureReal_def, (finite_a2ShiftPreimage_singleton n α).measure_zero volume]
    simp
  · rw [a2PreimageMeasure, volume_real_a2ShiftPreimage_Icc_eq_Ioo n hlt,
      a2ShiftPreimage_Ioo n hα hβ hlt]
    have hdisj : (↑(Finset.univ : Finset (Fin n → Bool)) : Set (Fin n → Bool)).PairwiseDisjoint
        (fun w ↦ a2PreimageOpenBranch w α β) := by
      rw [Finset.coe_univ]
      exact pairwiseDisjoint_a2ShiftPreimageOpenBranch n hα hβ hlt
    have hmeas : ∀ w ∈ (Finset.univ : Finset (Fin n → Bool)),
        MeasurableSet (a2PreimageOpenBranch w α β) :=
      fun _ _ ↦ measurableSet_Ioo
    have hfin : ∀ w ∈ (Finset.univ : Finset (Fin n → Bool)),
        volume (a2PreimageOpenBranch w α β) ≠ ⊤ := by
      intro w _
      rw [a2PreimageOpenBranch, symmIoo_def]
      exact measure_Ioo_lt_top.ne
    have hunion : (⋃ w : Fin n → Bool, a2PreimageOpenBranch w α β) =
        ⋃ w ∈ (Finset.univ : Finset (Fin n → Bool)), a2PreimageOpenBranch w α β := by
      simp
    rw [hunion, measureReal_def, measure_biUnion_finset hdisj hmeas,
      ENNReal.toReal_sum hfin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← measureReal_def, volume_real_a2PreimageOpenBranch_eq,
      volume_real_a2PreimageBranch w hα hαβ]
    ring

/-- **Lemma 4 (`lema1`)** (lines 239–243 of `PMR_2026.tex`):
For any segment $[\alpha, \beta] \subseteq I$ and any $n \in \mathbb{N}$,
$F_{n+1}(\alpha, \beta) =
F_n\left(\frac{1}{1/2 + \beta}, \frac{1}{1/2 + \alpha}\right) +
F_n\left(\frac{1}{1 + \beta}, \frac{1}{1 + \alpha}\right)$. -/
theorem a2PreimageMeasure_succ (n : ℕ) {α β : ℝ} (hα : 1 / 2 ≤ α) (hβ : β ≤ 1) (hαβ : α ≤ β) :
    a2PreimageMeasure (n + 1) α β =
      a2PreimageMeasure n (1 / (1 / 2 + β)) (1 / (1 / 2 + α)) +
        a2PreimageMeasure n (1 / (1 + β)) (1 / (1 + α)) := by
  have h1_lo : 1 / 2 ≤ 1 / (1 / 2 + β) := by
    rw [one_div_le_one_div (by norm_num) (by linarith)]
    linarith
  have h1_hi : 1 / (1 / 2 + α) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h1_le : 1 / (1 / 2 + β) ≤ 1 / (1 / 2 + α) := by
    rw [one_div_le_one_div (by linarith) (by linarith)]
    linarith
  have h2_lo : 1 / 2 ≤ 1 / (1 + β) := by
    rw [one_div_le_one_div (by norm_num) (by linarith)]
    linarith
  have h2_hi : 1 / (1 + α) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h2_le : 1 / (1 + β) ≤ 1 / (1 + α) := by
    rw [one_div_le_one_div (by linarith) (by linarith)]
    linarith
  rw [a2PreimageMeasure_eq_sum (n + 1) hα hβ hαβ,
    a2PreimageMeasure_eq_sum n h1_lo h1_hi h1_le,
    a2PreimageMeasure_eq_sum n h2_lo h2_hi h2_le]
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.snocEquiv_apply]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_bool]
  rw [add_comm (∑ x, _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hword : ∀ b : Bool, a2Word (Fin.snoc v b) = a2Word v ++ [a2Digit b] := by
    intro b
    rw [a2Word_succ_append]
    simp [Fin.init_snoc]
  rw [hword false, hword true]
  simp only [a2Digit_false, a2Digit_true, a2Den_append_singleton, a2PrevDen_append_singleton]
  set q : ℝ := a2Den (a2Word v)
  set qp : ℝ := a2PrevDen (a2Word v)
  have hq : 0 < q := a2Den_pos fun a ha ↦ pos_mem_a2Word v ha
  have hqp : 0 ≤ qp := a2PrevDen_nonneg fun a ha ↦ pos_mem_a2Word v ha
  have hbranch : ∀ {d : ℝ}, 0 < d → d + α ≠ 0 → d + β ≠ 0 →
      2 * (β - α) / ((q * d + qp + α * q) * (q * d + qp + β * q)) =
        2 * (1 / (d + α) - 1 / (d + β)) /
          ((q + 1 / (d + β) * qp) * (q + 1 / (d + α) * qp)) := by
    intro d hd hdα hdβ
    have hqd : 0 < q * d := mul_pos hq hd
    have hαq : 0 < α * q := mul_pos (by linarith) hq
    have hβq : 0 < β * q := mul_pos (by linarith) hq
    have hqa : q * d + qp + α * q ≠ 0 := by linarith
    have hqb : q * d + qp + β * q ≠ 0 := by linarith
    have h1 : q + 1 / (d + α) * qp = (q * d + qp + α * q) / (d + α) := by
      field_simp [hdα]
      ring
    have h2 : q + 1 / (d + β) * qp = (q * d + qp + β * q) / (d + β) := by
      field_simp [hdβ]
      ring
    rw [h1, h2]
    field_simp [hdα, hdβ, hqa, hqb]
    ring
  rw [hbranch (by norm_num) (by linarith) (by linarith),
    hbranch (by norm_num) (by linarith) (by linarith)]

/-- **Corollary 5** (lines 265–270 of `PMR_2026.tex`):
For every interval $[\alpha, \beta] \subseteq I$ and every $n \in \mathbb{N}$,
$F_n(\alpha, \beta) = F_n(1/2, \beta) - F_n(1/2, \alpha)$. -/
theorem a2PreimageMeasure_eq_sub (n : ℕ) {α β : ℝ} (hα : 1 / 2 ≤ α) (hαβ : α ≤ β) :
    a2PreimageMeasure n α β = a2PreimageMeasure n (1 / 2) β - a2PreimageMeasure n (1 / 2) α := by
  have hsub : a2ShiftPreimage n (Ico (1 / 2) α) ⊆ a2ShiftPreimage n (Icc (1 / 2) β) :=
    a2ShiftPreimage_mono n fun x hx ↦ ⟨hx.1, hx.2.le.trans hαβ⟩
  have hmeas : MeasurableSet (a2ShiftPreimage n (Ico (1 / 2) α)) :=
    measurableSet_a2ShiftPreimage n measurableSet_Ico
  have hfin : volume (a2ShiftPreimage n (Icc (1 / 2) β)) ≠ ⊤ := by
    have hle : volume (a2ShiftPreimage n (Icc (1 / 2) β)) ≤ volume a2UnitInterval :=
      measure_mono fun _ hx ↦ hx.1
    rw [a2UnitInterval_def] at hle
    exact ne_top_of_le_ne_top (by simp) hle
  simp only [a2PreimageMeasure, measureReal_def]
  rw [a2ShiftPreimage_Icc_eq_diff n hα hαβ,
    measure_sdiff hsub hmeas.nullMeasurableSet (ne_top_of_le_ne_top hfin (measure_mono hsub)),
    ENNReal.toReal_sub_of_le (measure_mono hsub) hfin]
  have hco := volume_real_a2ShiftPreimage_Ico_eq_Icc n hα
  simp only [measureReal_def] at hco
  rw [hco]
  ring

/-- **Theorem 6 (`lema2`)** (lines 272–277 of `PMR_2026.tex`):
For every $n \ge 2$ and every segment $[\alpha, \beta] \subseteq I$,
$\frac{\frac{32}{3}(\beta - \alpha)}{(\alpha + \frac{5}{6})(\beta + 3)} \le F_n(\alpha, \beta)
\le \frac{\frac{77}{6}(\beta - \alpha)}{(\alpha + 3)(\beta + \frac{5}{6})}$.
(Note: $n \ge 2$ is required so that $q_n / q_{n-1} \in [5/6, 3]$ holds.) -/
theorem a2PreimageMeasure_bounds {n : ℕ} (hn : 2 ≤ n) {α β : ℝ}
    (hα : 1 / 2 ≤ α) (hβ : β ≤ 1) (hαβ : α ≤ β) :
    (32 / 3 : ℝ) * (β - α) / ((α + 5 / 6) * (β + 3)) ≤ a2PreimageMeasure n α β ∧
      a2PreimageMeasure n α β ≤ (77 / 6 : ℝ) * (β - α) / ((α + 3) * (β + 5 / 6)) := by
  rw [a2PreimageMeasure_eq_sum n hα hβ hαβ]
  have hterm : ∀ u : Fin n → Bool,
      ((32 / 3 : ℝ) * (β - α) / ((α + 5 / 6) * (β + 3))) *
        (1 / ((a2Den (a2Word u) + (1 / 2 : ℝ) * a2PrevDen (a2Word u)) *
          (a2Den (a2Word u) + a2PrevDen (a2Word u)))) ≤
      2 * (β - α) / ((a2Den (a2Word u) + α * a2PrevDen (a2Word u)) *
        (a2Den (a2Word u) + β * a2PrevDen (a2Word u))) ∧
      2 * (β - α) / ((a2Den (a2Word u) + α * a2PrevDen (a2Word u)) *
        (a2Den (a2Word u) + β * a2PrevDen (a2Word u))) ≤
      ((77 / 6 : ℝ) * (β - α) / ((α + 3) * (β + 5 / 6))) *
        (1 / ((a2Den (a2Word u) + (1 / 2 : ℝ) * a2PrevDen (a2Word u)) *
          (a2Den (a2Word u) + a2PrevDen (a2Word u)))) := by
    intro u
    have hlen : 2 ≤ (a2Word u).length := by rwa [a2Word_length]
    have hne_nil : a2Word u ≠ [] := by
      intro hnil
      have := congr_arg List.length hnil
      simp at this
      omega
    have hw_a2 : ∀ a ∈ a2Word u, IsA2Digit a := fun a ha ↦ isA2Digit_mem_a2Word u ha
    have hw_pos : ∀ a ∈ a2Word u, 0 < a := fun a ha ↦ pos_mem_a2Word u ha
    obtain ⟨hz_lo, hz_hi⟩ := five_sixths_le_a2Den_div_a2PrevDen_and_le_three hlen hw_a2
    have hq : 0 < a2Den (a2Word u) := a2Den_pos hw_pos
    have hqp : 0 < a2PrevDen (a2Word u) := a2PrevDen_pos hne_nil hw_pos
    have hq_lo : (5 / 6 : ℝ) * a2PrevDen (a2Word u) ≤ a2Den (a2Word u) :=
      (le_div_iff₀ hqp).mp hz_lo
    have hq_hi : a2Den (a2Word u) ≤ 3 * a2PrevDen (a2Word u) :=
      (div_le_iff₀ hqp).mp hz_hi
    set q : ℝ := a2Den (a2Word u)
    set qp : ℝ := a2PrevDen (a2Word u)
    have hh1 : ∀ {γ : ℝ}, 1 / 2 ≤ γ → γ ≤ 1 →
        (4 / 3 : ℝ) / (γ + 5 / 6) ≤ (q + (1 / 2 : ℝ) * qp) / (q + γ * qp) ∧
          (q + (1 / 2 : ℝ) * qp) / (q + γ * qp) ≤ (7 / 2 : ℝ) / (γ + 3) := by
      intro γ hγ1 hγ2
      have hd1 : 0 < γ + 5 / 6 := by linarith
      have hd2 : 0 < q + γ * qp := by positivity
      have hd3 : 0 < γ + 3 := by linarith
      constructor
      · rw [div_le_div_iff₀ hd1 hd2]
        nlinarith
      · rw [div_le_div_iff₀ hd2 hd3]
        nlinarith
    have hh2 : ∀ {γ : ℝ}, 1 / 2 ≤ γ → γ ≤ 1 →
        (4 : ℝ) / (γ + 3) ≤ (q + qp) / (q + γ * qp) ∧
          (q + qp) / (q + γ * qp) ≤ (11 / 6 : ℝ) / (γ + 5 / 6) := by
      intro γ hγ1 hγ2
      have hd1 : 0 < γ + 3 := by linarith
      have hd2 : 0 < q + γ * qp := by positivity
      have hd3 : 0 < γ + 5 / 6 := by linarith
      constructor
      · rw [div_le_div_iff₀ hd1 hd2]
        nlinarith
      · rw [div_le_div_iff₀ hd2 hd3]
        nlinarith
    obtain ⟨h1α_lo, h1α_hi⟩ := hh1 hα (by linarith)
    obtain ⟨h2β_lo, h2β_hi⟩ := hh2 (by linarith) hβ
    have hα_pos : 0 < α := by linarith
    have hβ_pos : 0 < β := by linarith
    have hprod_lo : ((4 / 3 : ℝ) / (α + 5 / 6)) * ((4 : ℝ) / (β + 3)) ≤
        ((q + (1 / 2 : ℝ) * qp) * (q + qp)) / ((q + α * qp) * (q + β * qp)) := by
      calc ((4 / 3 : ℝ) / (α + 5 / 6)) * ((4 : ℝ) / (β + 3))
          ≤ ((q + (1 / 2 : ℝ) * qp) / (q + α * qp)) * ((q + qp) / (q + β * qp)) :=
            mul_le_mul h1α_lo h2β_lo (div_nonneg (by norm_num) (by linarith))
              (div_nonneg (by linarith [mul_nonneg hα_pos.le hqp.le])
                (by linarith [mul_nonneg hα_pos.le hqp.le]))
        _ = ((q + (1 / 2 : ℝ) * qp) * (q + qp)) / ((q + α * qp) * (q + β * qp)) :=
            div_mul_div_comm _ _ _ _
    have hprod_hi : ((q + (1 / 2 : ℝ) * qp) * (q + qp)) / ((q + α * qp) * (q + β * qp)) ≤
        ((7 / 2 : ℝ) / (α + 3)) * ((11 / 6 : ℝ) / (β + 5 / 6)) := by
      calc ((q + (1 / 2 : ℝ) * qp) * (q + qp)) / ((q + α * qp) * (q + β * qp))
          = ((q + (1 / 2 : ℝ) * qp) / (q + α * qp)) * ((q + qp) / (q + β * qp)) :=
            (div_mul_div_comm _ _ _ _).symm
        _ ≤ ((7 / 2 : ℝ) / (α + 3)) * ((11 / 6 : ℝ) / (β + 5 / 6)) :=
            mul_le_mul h1α_hi h2β_hi
              (div_nonneg (by linarith) (by linarith [mul_nonneg hβ_pos.le hqp.le]))
              (div_nonneg (by norm_num) (by linarith))
    have hW1 : 0 < q + (1 / 2 : ℝ) * qp := by linarith
    have hW2 : 0 < q + qp := by linarith
    have hW : 0 < 1 / ((q + (1 / 2 : ℝ) * qp) * (q + qp)) := one_div_pos.mpr (mul_pos hW1 hW2)
    have hdiff_nn : 0 ≤ β - α := sub_nonneg.mpr hαβ
    have hid : 2 * (β - α) / ((q + α * qp) * (q + β * qp)) =
        2 * (β - α) * (((q + (1 / 2 : ℝ) * qp) * (q + qp)) / ((q + α * qp) * (q + β * qp))) *
          (1 / ((q + (1 / 2 : ℝ) * qp) * (q + qp))) := by
      have hd_a : (q + α * qp) * (q + β * qp) ≠ 0 := by
        have ha1 : 0 < q + α * qp := by linarith [mul_nonneg hα_pos.le hqp.le]
        have ha2 : 0 < q + β * qp := by linarith [mul_nonneg hβ_pos.le hqp.le]
        exact (mul_pos ha1 ha2).ne'
      have hd_w : (q + (1 / 2 : ℝ) * qp) * (q + qp) ≠ 0 := (mul_pos hW1 hW2).ne'
      field_simp [hd_a, hd_w]
    rw [hid]
    refine ⟨?_, ?_⟩
    · refine mul_le_mul_of_nonneg_right ?_ hW.le
      calc (32 / 3 : ℝ) * (β - α) / ((α + 5 / 6) * (β + 3))
          = 2 * (β - α) * (((4 / 3 : ℝ) / (α + 5 / 6)) * ((4 : ℝ) / (β + 3))) := by
            rw [div_mul_div_comm]
            ring
        _ ≤ 2 * (β - α) * (((q + (1 / 2 : ℝ) * qp) * (q + qp)) / ((q + α * qp) * (q + β * qp))) :=
            mul_le_mul_of_nonneg_left hprod_lo (by linarith)
    · refine mul_le_mul_of_nonneg_right ?_ hW.le
      calc 2 * (β - α) * (((q + (1 / 2 : ℝ) * qp) * (q + qp)) / ((q + α * qp) * (q + β * qp)))
          ≤ 2 * (β - α) * (((7 / 2 : ℝ) / (α + 3)) * ((11 / 6 : ℝ) / (β + 5 / 6))) :=
            mul_le_mul_of_nonneg_left hprod_hi (by linarith)
        _ = (77 / 6 : ℝ) * (β - α) / ((α + 3) * (β + 5 / 6)) := by
            rw [div_mul_div_comm]
            ring
  constructor
  · calc (32 / 3 : ℝ) * (β - α) / ((α + 5 / 6) * (β + 3))
        = ((32 / 3 : ℝ) * (β - α) / ((α + 5 / 6) * (β + 3))) *
            (∑ u : Fin n → Bool, 1 / ((a2Den (a2Word u) + (1 / 2 : ℝ) * a2PrevDen (a2Word u)) *
              (a2Den (a2Word u) + a2PrevDen (a2Word u)))) := by
          rw [sum_a2Cylinder_weight_eq_one n, mul_one]
      _ = ∑ u : Fin n → Bool,
            ((32 / 3 : ℝ) * (β - α) / ((α + 5 / 6) * (β + 3))) *
              (1 / ((a2Den (a2Word u) + (1 / 2 : ℝ) * a2PrevDen (a2Word u)) *
                (a2Den (a2Word u) + a2PrevDen (a2Word u)))) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ u : Fin n → Bool,
            2 * (β - α) / ((a2Den (a2Word u) + α * a2PrevDen (a2Word u)) *
              (a2Den (a2Word u) + β * a2PrevDen (a2Word u))) :=
          Finset.sum_le_sum fun u _ ↦ (hterm u).1
  · calc ∑ u : Fin n → Bool,
          2 * (β - α) / ((a2Den (a2Word u) + α * a2PrevDen (a2Word u)) *
            (a2Den (a2Word u) + β * a2PrevDen (a2Word u)))
        ≤ ∑ u : Fin n → Bool,
            ((77 / 6 : ℝ) * (β - α) / ((α + 3) * (β + 5 / 6))) *
              (1 / ((a2Den (a2Word u) + (1 / 2 : ℝ) * a2PrevDen (a2Word u)) *
                (a2Den (a2Word u) + a2PrevDen (a2Word u)))) :=
          Finset.sum_le_sum fun u _ ↦ (hterm u).2
      _ = ((77 / 6 : ℝ) * (β - α) / ((α + 3) * (β + 5 / 6))) *
            (∑ u : Fin n → Bool, 1 / ((a2Den (a2Word u) + (1 / 2 : ℝ) * a2PrevDen (a2Word u)) *
              (a2Den (a2Word u) + a2PrevDen (a2Word u)))) := by
          rw [Finset.mul_sum]
      _ = (77 / 6 : ℝ) * (β - α) / ((α + 3) * (β + 5 / 6)) := by
          rw [sum_a2Cylinder_weight_eq_one n, mul_one]

end Papers.arxiv_2606_03229
