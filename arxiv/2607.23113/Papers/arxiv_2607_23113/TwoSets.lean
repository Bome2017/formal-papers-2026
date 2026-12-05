module

public import Papers.arxiv_2607_23113.PeriodicExamples

import Papers.arxiv_2607_23113.BanachZeroOne
import Papers.arxiv_2607_23113.ShiftedIntersections

/-!
# Linear Relations Modulo Meager Sets for Pairs of Sets on the Real Line

Complete characterization of the unweighted two-set relation set $\mathcal{D}(A, B)$ on the real
line $\mathbb{R}$ when neither $A$ nor $B$ is meager or comeager, formalizing Section 2.2 and
Section 4 of Marek Balcerzak and Paolo Leonetti, *Linear relations modulo meager sets*
(`arXiv:2607.23113`, `main8.tex`), under standard Lean axioms.

For Baire-measurable subsets $A, B \subseteq \mathbb{R}$ each of which is neither meager nor
comeager, we prove the five-way equivalence between:
- $\{A, B\}$ forming a partition of $\mathbb{R}$ modulo meager sets;
- $\mathcal{D}(A, B) = \{(x, x + r z) : x \in \mathbb{R},\, z \in \mathbb{Z}\}$ for some
  $r \in \mathbb{R}$;
- inclusion of the principal diagonal $\Delta_2 \subseteq \mathcal{D}(A, B)$;
- $(0, 0) \in \mathcal{D}(A, B)'$;
- existence of an injective sequence $(x_n, y_n) \to (0, 0)$ in $\mathbb{R}^2$ such that
  $\mathbf{1}_{A + \{x_n\}} + \mathbf{1}_{B + \{y_n\}} =_b \mathbf{1}_A + \mathbf{1}_B$ for all
  $n \in \mathbb{N}$.

We also establish the coset decomposition identity
$\{(x, x + r z) : x \in \mathbb{R},\, z \in \mathbb{Z}\} = \Delta_2 + (\{0\} \times r\mathbb{Z})$,
record the equal-weight specialization $\mathcal{D}_{c,c}(A, B) = \mathcal{D}(A, B)$ for $c \neq 0$,
and provide three intended-domain witnesses realizing the non-periodic partition regime $r = 0$ on
$((-\infty, 0), [0, \infty))$, the periodic partition regime $r = 3 > 0$ on
$(\{x : \lfloor x \rfloor \in 3\mathbb{Z}\}, \{x : \lfloor x \rfloor \in \{1,2\} + 3\mathbb{Z}\})$,
and the non-partition regime on $((0, 1), (1, 2))$.

## Main declarations

- **Two-set relation-set reductions and coset decomposition**:
  - `TopologicalSpace.mem_meagreRelSet_fin_two_iff`: explicit two-summand indicator characterization
    of membership in `meagreRelSet ![A, B]`.
  - `TopologicalSpace.meagreLinearRelSet_pair_const_eq_meagreRelSet`: equality
    $\mathcal{D}_{c,c}(A, B) = \mathcal{D}(A, B)$ for any nonzero real weight $c \neq 0$.
  - `TopologicalSpace.IsModMeagrePartition.mem_meagreRelSet_fin_two_iff_sub_mem_meagreStabilizer`:
    reduction of `v ∈ meagreRelSet ![A, B]` to `v 1 - v 0 ∈ meagreStabilizer B` when $\{A, B\}$ is a
    partition modulo meager sets in a topological additive group.
  - `TopologicalSpace.setOf_fin_two_add_mul_int_eq_principalDiag_add_prependZero`: identity between
    $\{(x, x + r z) : x \in \mathbb{R},\, z \in \mathbb{Z}\}$ and
    $\Delta_2 + (\{0\} \times r\mathbb{Z})$.
  - `TopologicalSpace.zero_mem_derivedSet_meagreRelSet_fin_two_iff`: unconditional equivalence
    between $(0, 0) \in \mathcal{D}(A, B)'$ and the existence of an injective sequence in
    $\mathbb{R} \times \mathbb{R}$ converging to $(0, 0)$ along which shifted indicator sums agree
    modulo meager sets.
- **Characterization of $\mathcal{D}(A, B)$ for non-meager, non-comeager Baire sets**:
  - `TopologicalSpace.meagreRelSet_fin_two_tfae`: five-way equivalence `(D1)–(D4)` formulated with
    `¬ IsMeagre` and `∉ residual ℝ`.
  - `TopologicalSpace.meagreRelSet_fin_two_compl_tfae`: five-way equivalence `(D1)–(D4)` formulated
    directly with `¬ IsMeagre A`, `¬ IsMeagre Aᶜ`, `¬ IsMeagre B`, and `¬ IsMeagre Bᶜ`.
  - `TopologicalSpace.exists_meagreRelSet_fin_two_eq_principalDiag_add_of_isModMeagrePartition`:
    forward coset decomposition $\mathcal{D}(A, B) = \Delta_2 + (\{0\} \times r\mathbb{Z})$ for a
    modulo-meager partition $\{A, B\}$.
  - `TopologicalSpace.isModMeagrePartition_fin_two_iff_exists_eq_principalDiag_add_prependZero`:
    equivalence between `IsModMeagrePartition ![A, B]` and
    $\mathcal{D}(A, B) = \Delta_2 + (\{0\} \times r\mathbb{Z})$ for some $r \in \mathbb{R}$.
- **Intended-domain witnesses (`r = 0`, `r = 3 > 0`, and non-partition)**:
  - `TopologicalSpace.meagreStabilizer_Ici_zero`: single-set stabilizer
    $\mathcal{D}([0, \infty)) = \{0\}$.
  - `TopologicalSpace.halfLineTwoSetWitness`: non-periodic partition witness $A = (-\infty, 0)$,
    $B = [0, \infty)$ realizing $r = 0$ with $\mathcal{D}(A, B) = \Delta_2$.
  - `TopologicalSpace.meagreStabilizer_floorModThreeSet_zero`: single-set stabilizer
    $\mathcal{D}(\{x \in \mathbb{R} : \lfloor x \rfloor \in 3\mathbb{Z}\}) = 3\mathbb{Z}$.
  - `TopologicalSpace.periodicModThreeTwoSetWitness`: periodic partition witness
    $A = \mathrm{floorModThreeSet}\,\{0\}$, $B = \mathrm{floorModThreeSet}\,\{1, 2\}$ realizing
    $r = 3 > 0$ with $\mathcal{D}(A, B) = \{(x, x + 3 z) : x \in \mathbb{R},\, z \in \mathbb{Z}\}
    \neq \Delta_2$.
  - `TopologicalSpace.disjointIntervalsTwoSetWitness`: non-partition witness $A = (0, 1)$,
    $B = (1, 2)$ satisfying all standing hypotheses while failing `IsModMeagrePartition ![A, B]`,
    $\Delta_2 \subseteq \mathcal{D}(A, B)$, and $(0, 0) \in \mathcal{D}(A, B)'$.

## Source correspondence

Coverage of `main8.tex`:
- Section 2.2 & Section 4, Theorem 2.8 (`\label{thm:twodimensional}`, `lines 346–370, 1405–1437`):
  - Equal-weight reduction $k = 2$, $\alpha_1 = \alpha_2 \neq 0$ (`line 346`):
    `TopologicalSpace.mem_meagreRelSet_fin_two_iff`,
    `TopologicalSpace.meagreLinearRelSet_pair_const_eq_meagreRelSet`.
  - Equivalence of `(D1)–(D4)` and partition-stabilizer reduction
    (`\label{item1twodimensional}`, `\label{item2twodimensional}`, `\label{item2Btwodimensional}`,
    `\label{item3twodimensional}`, `lines 348–366, 1405–1437`):
    `TopologicalSpace.IsModMeagrePartition.mem_meagreRelSet_fin_two_iff_sub_mem_meagreStabilizer`,
    `TopologicalSpace.zero_mem_derivedSet_meagreRelSet_fin_two_iff`,
    `TopologicalSpace.meagreRelSet_fin_two_tfae`,
    `TopologicalSpace.meagreRelSet_fin_two_compl_tfae`.
  - Equivalent coset rewriting $\mathcal{D}(A, B) = \Delta_2 + (\{0\} \times r\mathbb{Z})$
    (`line 370`):
    `TopologicalSpace.setOf_fin_two_add_mul_int_eq_principalDiag_add_prependZero`,
    `TopologicalSpace.exists_meagreRelSet_fin_two_eq_principalDiag_add_of_isModMeagrePartition`,
    `TopologicalSpace.isModMeagrePartition_fin_two_iff_exists_eq_principalDiag_add_prependZero`.
  - Concrete instantiations for $r = 0$, $r = 3 > 0$, and non-partition pairs (`lines 348–377`):
    `TopologicalSpace.meagreStabilizer_Ici_zero`,
    `TopologicalSpace.halfLineTwoSetWitness`,
    `TopologicalSpace.meagreStabilizer_floorModThreeSet_zero`,
    `TopologicalSpace.periodicModThreeTwoSetWitness`,
    `TopologicalSpace.disjointIntervalsTwoSetWitness`.
-/

public section

open Filter Function Set
open scoped Pointwise Topology

namespace Papers.arxiv_2607_23113

open TopologicalSpace

/-! ### 1. Two-set relation-set API, partition reduction, and coset decomposition -/

section TwoSetGeneral

/-- In an additive topological group $X$, a pair $v : \mathrm{Fin}\,2 \to X$ belongs to
`meagreRelSet ![A, B]` if and only if $\mathbf{1}_{A + \{v_0\}} + \mathbf{1}_{B + \{v_1\}}$ agrees
modulo meager sets with $\mathbf{1}_A + \mathbf{1}_B$. -/
theorem mem_meagreRelSet_fin_two_iff {X : Type*} [TopologicalSpace X] [AddGroup X]
    {A B : Set X} {v : Fin 2 → X} :
    v ∈ meagreRelSet ![A, B] ↔
      (fun z ↦ (A + {v 0}).indicator (1 : X → ℝ) z +
        (B + {v 1}).indicator (1 : X → ℝ) z) =ᵇ
        (fun z ↦ A.indicator (1 : X → ℝ) z + B.indicator (1 : X → ℝ) z) := by
  rw [mem_meagreRelSet_iff]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- For $k = 2$ and any nonzero common weight $c \neq 0$, the weighted linear relation set
$\mathcal{D}_{c,c}(A, B)$ coincides with the unweighted relation set $\mathcal{D}(A, B)$. -/
theorem meagreLinearRelSet_pair_const_eq_meagreRelSet
    {X : Type*} [TopologicalSpace X] [AddGroup X] {c : ℝ} (hc : c ≠ 0) (A B : Set X) :
    meagreLinearRelSet ![c, c] ![A, B] = meagreRelSet ![A, B] := by
  have hconst : (![c, c] : Fin 2 → ℝ) = fun _ ↦ c := by
    ext i
    fin_cases i <;> rfl
  rw [hconst, meagreLinearRelSet_const_eq_meagreRelSet hc]

/-- If $\{A, B\}$ is a partition of a topological additive group $X$ modulo meager sets, then a
shift pair $v : \mathrm{Fin}\,2 \to X$ belongs to `meagreRelSet ![A, B]` if and only if
$v_1 - v_0$ belongs to `meagreStabilizer B`. -/
theorem IsModMeagrePartition.mem_meagreRelSet_fin_two_iff_sub_mem_meagreStabilizer
    {X : Type*} [TopologicalSpace X] [AddGroup X] [IsTopologicalAddGroup X]
    {A B : Set X} (hAB : IsModMeagrePartition ![A, B]) {v : Fin 2 → X} :
    v ∈ meagreRelSet ![A, B] ↔ v 1 - v 0 ∈ meagreStabilizer B := by
  have hsum : (fun z ↦ A.indicator (1 : X → ℝ) z + B.indicator (1 : X → ℝ) z) =ᵇ 1 := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
      hAB.sum_indicator_one_residualEq
  have hshift_sum :
      (fun z ↦ (A + {v 0}).indicator (1 : X → ℝ) z +
        (B + {v 0}).indicator (1 : X → ℝ) z) =ᵇ 1 := by
    have hcomp := residualEq_comp_sub_right hsum (v 0)
    filter_upwards [hcomp] with z hz
    simpa only [add_singleton_indicator_one_apply, Pi.one_apply] using hz
  have hbase_eq :
      (fun z ↦ A.indicator (1 : X → ℝ) z + B.indicator (1 : X → ℝ) z) =ᵇ
        (fun z ↦ (A + {v 0}).indicator (1 : X → ℝ) z +
          (B + {v 0}).indicator (1 : X → ℝ) z) :=
    hsum.trans hshift_sum.symm
  rw [mem_meagreRelSet_fin_two_iff]
  have hcancel :
      ((fun z ↦ (A + {v 0}).indicator (1 : X → ℝ) z +
          (B + {v 1}).indicator (1 : X → ℝ) z) =ᵇ
        (fun z ↦ A.indicator (1 : X → ℝ) z + B.indicator (1 : X → ℝ) z)) ↔
      (B + {v 1}).indicator (1 : X → ℝ) =ᵇ (B + {v 0}).indicator (1 : X → ℝ) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · filter_upwards [h.trans hbase_eq] with z hz
      exact add_left_cancel hz
    · refine (EventuallyEq.refl _ _).add h |>.trans hbase_eq.symm
  rw [hcancel, ← residualEq_iff_indicator_one_residualEq,
    ← residualEq_add_singleton_iff (-v 0), add_singleton_add_singleton,
    add_singleton_add_singleton, ← sub_eq_add_neg, add_neg_cancel, add_singleton_zero,
    mem_meagreStabilizer_iff]

/-- For every $r \in \mathbb{R}$, the shear-coset family
$\{(x, x + r z) \in \mathbb{R}^2 : x \in \mathbb{R},\, z \in \mathbb{Z}\}$ equals the Minkowski sum
$\Delta_2 + (\{0\} \times r\mathbb{Z})$. -/
theorem setOf_fin_two_add_mul_int_eq_principalDiag_add_prependZero (r : ℝ) :
    {v : Fin 2 → ℝ | ∃ (x : ℝ) (z : ℤ), v = ![x, x + r * (z : ℝ)]} =
      principalDiag ℝ 2 +
        prependZero 2 '' {y : Fin 1 → ℝ | y 0 ∈ AddSubgroup.zmultiples r} := by
  ext v
  rw [mem_principalDiag_add_image_prependZero_iff (by decide : 1 ≤ 2)]
  simp only [Set.mem_ofPred_eq, tailFamily_apply, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, z, rfl⟩
    refine ⟨z, ?_⟩
    change (z : ℝ) * r = ![x, x + r * (z : ℝ)] 1 - ![x, x + r * (z : ℝ)] 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rintro ⟨z, hz⟩
    refine ⟨v 0, z, ?_⟩
    ext i
    fin_cases i
    · rfl
    · simp only [Fin.mk_one, Matrix.cons_val_one]
      change v 1 = v 0 + r * (z : ℝ)
      have hz' : (z : ℝ) * r = v 1 - v 0 := hz
      linarith

end TwoSetGeneral

/-! ### 2. Derived-set and sequential equivalence at the origin -/

section DerivedSetSeqEquiv

/-- For arbitrary subsets $A, B \subseteq \mathbb{R}$, the origin $(0, 0)$ belongs to the derived
set of `meagreRelSet ![A, B]` if and only if there exists an injective sequence
$s : \mathbb{N} \to \mathbb{R} \times \mathbb{R}$ converging to $(0, 0)$ such that
$\mathbf{1}_{A + \{s_{n,1}\}} + \mathbf{1}_{B + \{s_{n,2}\}} =_b \mathbf{1}_A + \mathbf{1}_B$ for
all $n \in \mathbb{N}$. -/
theorem zero_mem_derivedSet_meagreRelSet_fin_two_iff (A B : Set ℝ) :
    (0 : Fin 2 → ℝ) ∈ derivedSet (meagreRelSet ![A, B]) ↔
      ∃ s : ℕ → ℝ × ℝ,
        Function.Injective s ∧
        Filter.Tendsto s Filter.atTop (𝓝 (0, 0)) ∧
        ∀ n, (fun z ↦ (A + {(s n).1}).indicator (1 : ℝ → ℝ) z +
          (B + {(s n).2}).indicator (1 : ℝ → ℝ) z) =ᵇ
            (fun z ↦ A.indicator (1 : ℝ → ℝ) z + B.indicator (1 : ℝ → ℝ) z) := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · rw [mem_derivedSet, accPt_iff_nhds] at h0
    have hball : ∀ r : ℝ, 0 < r →
        ∃ v : Fin 2 → ℝ, v ∈ meagreRelSet ![A, B] ∧ ‖v‖ < r ∧ v ≠ 0 := by
      intro r hr
      rcases h0 (Metric.ball 0 r) (Metric.ball_mem_nhds 0 hr) with ⟨v, ⟨hvB, hvD⟩, hv_ne⟩
      rw [Metric.mem_ball, dist_zero_right] at hvB
      exact ⟨v, hvD, hvB, hv_ne⟩
    let S := {v : Fin 2 → ℝ // v ∈ meagreRelSet ![A, B] ∧ v ≠ 0}
    obtain ⟨v₀, hv₀D, hv₀_lt, hv₀_ne⟩ := hball 1 zero_lt_one
    have hstep : ∀ (n : ℕ) (w : S),
        ∃ w' : S, ‖w'.1‖ < min ((1 : ℝ) / ((n : ℝ) + 2)) ‖w.1‖ := by
      intro n w
      have hr : 0 < min ((1 : ℝ) / ((n : ℝ) + 2)) ‖w.1‖ :=
        lt_min (by positivity) (norm_pos_iff.mpr w.2.2)
      obtain ⟨y, hyD, hy_lt, hy_ne⟩ := hball _ hr
      exact ⟨⟨y, hyD, hy_ne⟩, hy_lt⟩
    choose next hnext using hstep
    let seq : ℕ → S := Nat.rec ⟨v₀, hv₀D, hv₀_ne⟩ next
    let v : ℕ → Fin 2 → ℝ := fun n ↦ (seq n).1
    have hv_anti : StrictAnti (fun n ↦ ‖v n‖) :=
      strictAnti_nat_of_succ_lt fun n ↦ (hnext n (seq n)).trans_le (min_le_right _ _)
    have hv_inj : Function.Injective v := fun m n hmn ↦
      hv_anti.injective (congrArg norm hmn)
    have hv_bound : ∀ n, ‖v n‖ ≤ (1 : ℝ) / ((n : ℝ) + 1) := by
      rintro (_ | n)
      · change ‖v₀‖ ≤ (1 : ℝ) / ((0 : ℕ) + 1)
        norm_num
        exact hv₀_lt.le
      · have hlt := (hnext n (seq n)).trans_le (min_le_left _ _)
        have heq : (n : ℝ) + 2 = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        exact heq ▸ hlt.le
    have hv_lim : Filter.Tendsto v Filter.atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero (fun n ↦ norm_nonneg (v n)) hv_bound tendsto_one_div_add_atTop_nhds_zero_nat
    let s : ℕ → ℝ × ℝ := fun n ↦ (v n 0, v n 1)
    have hs_inj : Function.Injective s := by
      intro m n hmn
      apply hv_inj
      ext i
      fin_cases i
      · exact congrArg Prod.fst hmn
      · exact congrArg Prod.snd hmn
    have hs_lim : Filter.Tendsto s Filter.atTop (𝓝 (0, 0)) :=
      (tendsto_pi_nhds.mp hv_lim 0).prodMk_nhds (tendsto_pi_nhds.mp hv_lim 1)
    exact ⟨s, hs_inj, hs_lim, fun n ↦ mem_meagreRelSet_fin_two_iff.mp (seq n).2.1⟩
  · rintro ⟨s, hinj, hlim, hrel⟩
    let t : ℕ → Fin 2 → ℝ := fun n ↦ ![(s n).1, (s n).2]
    have ht_inj : Function.Injective t := by
      intro m n hmn
      apply hinj
      exact Prod.ext (congrFun hmn 0) (congrFun hmn 1)
    have ht_mem : ∀ n, t n ∈ meagreRelSet ![A, B] := fun n ↦
      mem_meagreRelSet_fin_two_iff.mpr (hrel n)
    have ht_lim : Filter.Tendsto t Filter.atTop (𝓝 0) := by
      refine tendsto_pi_nhds.mpr fun i ↦ ?_
      fin_cases i
      · exact (continuous_fst.tendsto (0, 0)).comp hlim
      · exact (continuous_snd.tendsto (0, 0)).comp hlim
    rw [mem_derivedSet, accPt_iff_nhds]
    intro U hU
    rcases Filter.eventually_atTop.mp (ht_lim.eventually hU) with ⟨N, hN⟩
    by_cases hN0 : t N = 0
    · refine ⟨t (N + 1), ⟨hN (N + 1) (Nat.le_succ N), ht_mem (N + 1)⟩, ?_⟩
      intro hsucc0
      exact Nat.succ_ne_self N (ht_inj (hsucc0.trans hN0.symm))
    · exact ⟨t N, ⟨hN N (le_refl N), ht_mem N⟩, hN0⟩

end DerivedSetSeqEquiv

/-! ### 3. Five-way characterization for pairs of non-meager, non-comeager Baire sets -/

section TwoDimensionalCharacterization

private lemma eventually_fst_ne_zero_of_tendsto_indicator_add_residualEq
    {A B : Set ℝ} (hB : BaireMeasurableSet B) (hBm : ¬ IsMeagre B) (hBr : B ∉ residual ℝ)
    {s : ℕ → ℝ × ℝ} (hinj : Function.Injective s)
    (hlim : Filter.Tendsto s Filter.atTop (𝓝 (0, 0)))
    (hrel : ∀ n, (fun z ↦ (A + {(s n).1}).indicator (1 : ℝ → ℝ) z +
      (B + {(s n).2}).indicator (1 : ℝ → ℝ) z) =ᵇ
        (fun z ↦ A.indicator (1 : ℝ → ℝ) z + B.indicator (1 : ℝ → ℝ) z)) :
    ∀ᶠ n in Filter.atTop, (s n).1 ≠ 0 := by
  let S : Set ℕ := {n : ℕ | (s n).1 = 0}
  by_cases hfin : S.Finite
  · rcases hfin.bddAbove with ⟨M, hM⟩
    refine Filter.eventually_atTop.mpr ⟨M + 1, fun n hn hzero ↦ ?_⟩
    exact Nat.not_succ_le_self M (hn.trans (hM hzero))
  · exfalso
    have hinf : S.Infinite := hfin
    let e : ℕ ↪ S := hinf.natEmbedding
    let u : ℕ → ℝ := fun k ↦ (s (e k).1).2
    have hu_inj : Function.Injective u := by
      intro j k hjk
      have hs_eq : s (e j).1 = s (e k).1 :=
        Prod.ext ((e j).2.trans (e k).2.symm) hjk
      exact e.injective (Subtype.ext (hinj hs_eq))
    have hu_mem : ∀ k, B + {u k} =ᵇ B := by
      intro k
      rw [residualEq_iff_indicator_one_residualEq]
      have hk0 : (s (e k).1).1 = 0 := (e k).2
      filter_upwards [hrel (e k).1] with z hz
      rw [hk0, add_singleton_zero] at hz
      exact add_left_cancel hz
    have he_inj : Function.Injective (fun k : ℕ ↦ (e k).1) :=
      Subtype.val_injective.comp e.injective
    have he_top : Filter.Tendsto (fun k : ℕ ↦ (e k).1) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      have hfin_pre : ((fun k : ℕ ↦ (e k).1) ⁻¹' Set.Iio b).Finite :=
        (Set.finite_Iio b).preimage he_inj.injOn
      rcases hfin_pre.bddAbove with ⟨M, hM⟩
      refine ⟨M + 1, fun k hk ↦ ?_⟩
      by_contra hlt
      exact Nat.not_succ_le_self M (hk.trans (hM (Nat.lt_of_not_ge hlt)))
    have hu_lim : Filter.Tendsto u Filter.atTop (𝓝 0) :=
      ((continuous_snd.tendsto (0, 0)).comp hlim).comp he_top
    have h21 : (∃ w : ℕ → ℝ, Function.Injective w ∧ (∀ k, B + {w k} =ᵇ B) ∧
        Filter.Tendsto w Filter.atTop (𝓝 0)) ↔ (B =ᵇ (∅ : Set ℝ) ∨ B =ᵇ Set.univ) :=
      (meagreStabilizer_real_seq_tfae hB).out 2 1
    rcases isMeagre_or_mem_residual_iff_residualEq_empty_or_univ.mpr
        (h21.mp ⟨u, hu_inj, hu_mem, hu_lim⟩) with hm | hr
    · exact hBm hm
    · exact hBr hr

private lemma inter_and_compl_inter_eq_of_indicator_one_add_eq
    {A B : Set ℝ} {x y z : ℝ}
    (hz : (A + {x}).indicator (1 : ℝ → ℝ) z + (B + {y}).indicator (1 : ℝ → ℝ) z =
      A.indicator (1 : ℝ → ℝ) z + B.indicator (1 : ℝ → ℝ) z) :
    ((z ∈ (A + {x}) ∩ (B + {y}) ↔ z ∈ A ∩ B) ∧
      (z ∈ (Aᶜ + {x}) ∩ (Bᶜ + {y}) ↔ z ∈ Aᶜ ∩ Bᶜ)) := by
  classical
  rw [compl_add_singleton, compl_add_singleton]
  simp only [Set.mem_inter_iff, Set.mem_compl_iff]
  have hA1 : (A + {x}).indicator (1 : ℝ → ℝ) z = if z ∈ A + {x} then 1 else 0 := by
    simp [Set.indicator_apply]
  have hB1 : (B + {y}).indicator (1 : ℝ → ℝ) z = if z ∈ B + {y} then 1 else 0 := by
    simp [Set.indicator_apply]
  have hA0 : A.indicator (1 : ℝ → ℝ) z = if z ∈ A then 1 else 0 := by
    simp [Set.indicator_apply]
  have hB0 : B.indicator (1 : ℝ → ℝ) z = if z ∈ B then 1 else 0 := by
    simp [Set.indicator_apply]
  rw [hA1, hB1, hA0, hB0] at hz
  by_cases h1 : z ∈ A + {x} <;> by_cases h2 : z ∈ B + {y} <;>
    by_cases h3 : z ∈ A <;> by_cases h4 : z ∈ B <;>
    simp only [h1, h2, h3, h4, ↓reduceIte] at hz ⊢ <;>
    norm_num at hz <;> tauto

private lemma exists_meagreRelSet_fin_two_eq_setOf_of_isModMeagrePartition
    {A B : Set ℝ} (hB : BaireMeasurableSet B) (hBm : ¬ IsMeagre B) (hBr : B ∉ residual ℝ)
    (hAB : IsModMeagrePartition ![A, B]) :
    ∃ r : ℝ, meagreRelSet ![A, B] =
      {v : Fin 2 → ℝ | ∃ (x : ℝ) (z : ℤ), v = ![x, x + r * (z : ℝ)]} := by
  rcases exists_meagreStabilizer_eq_range_zsmul_of_not_isMeagre hB hBm hBr with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  ext v
  rw [hAB.mem_meagreRelSet_fin_two_iff_sub_mem_meagreStabilizer, hr, Set.mem_range,
    Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz⟩
    refine ⟨v 0, z, ?_⟩
    ext i
    fin_cases i
    · rfl
    · simp only [Fin.mk_one, Matrix.cons_val_one]
      change v 1 = v 0 + r * (z : ℝ)
      have hz' : (z : ℝ) * r = v 1 - v 0 := by simpa only [zsmul_eq_mul] using hz
      linarith
  · rintro ⟨x, z, rfl⟩
    refine ⟨z, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zsmul_eq_mul]
    ring

/-- For Baire-measurable subsets $A, B \subseteq \mathbb{R}$ each of which is neither meager nor
comeager in $\mathbb{R}$, the following five conditions are equivalent:
1. $\{A, B\}$ is a partition of $\mathbb{R}$ modulo meager sets (`IsModMeagrePartition ![A, B]`).
2. $\mathcal{D}(A, B) = \{(x, x + r z) : x \in \mathbb{R},\, z \in \mathbb{Z}\}$ for some
   $r \in \mathbb{R}$.
3. $\Delta_2 \subseteq \mathcal{D}(A, B)$.
4. $(0, 0) \in \mathcal{D}(A, B)'$.
5. There exists an injective sequence $s : \mathbb{N} \to \mathbb{R} \times \mathbb{R}$ converging
   to $(0, 0)$ such that
   $\mathbf{1}_{A + \{s_{n,1}\}} + \mathbf{1}_{B + \{s_{n,2}\}} =_b \mathbf{1}_A + \mathbf{1}_B$
   for all $n \in \mathbb{N}$. -/
theorem meagreRelSet_fin_two_tfae
    {A B : Set ℝ} (hA : BaireMeasurableSet A) (hB : BaireMeasurableSet B)
    (hAm : ¬ IsMeagre A) (hAr : A ∉ residual ℝ)
    (hBm : ¬ IsMeagre B) (hBr : B ∉ residual ℝ) :
    List.TFAE
      [ IsModMeagrePartition ![A, B],
        ∃ r : ℝ, meagreRelSet ![A, B] =
          {v : Fin 2 → ℝ | ∃ (x : ℝ) (z : ℤ), v = ![x, x + r * (z : ℝ)]},
        principalDiag ℝ 2 ⊆ meagreRelSet ![A, B],
        (0 : Fin 2 → ℝ) ∈ derivedSet (meagreRelSet ![A, B]),
        ∃ s : ℕ → ℝ × ℝ,
          Function.Injective s ∧
          Filter.Tendsto s Filter.atTop (𝓝 (0, 0)) ∧
          ∀ n, (fun z ↦ (A + {(s n).1}).indicator (1 : ℝ → ℝ) z +
            (B + {(s n).2}).indicator (1 : ℝ → ℝ) z) =ᵇ
              (fun z ↦ A.indicator (1 : ℝ → ℝ) z + B.indicator (1 : ℝ → ℝ) z) ] := by
  tfae_have 1 → 2 :=
    exists_meagreRelSet_fin_two_eq_setOf_of_isModMeagrePartition hB hBm hBr
  tfae_have 2 → 3 := by
    rintro ⟨r, hr⟩ v hv
    rcases mem_principalDiag_iff.mp hv with ⟨x, rfl⟩
    rw [hr, Set.mem_ofPred_eq]
    refine ⟨x, 0, ?_⟩
    ext i
    fin_cases i <;> simp
  tfae_have 3 → 4 := by
    intro h3
    rw [mem_derivedSet, accPt_iff_nhds]
    intro U hU
    let φ : ℝ → Fin 2 → ℝ := fun t _ ↦ t
    have hφ_cont : Continuous φ := continuous_pi fun _ ↦ continuous_id
    have hpre : φ ⁻¹' U ∈ 𝓝 (0 : ℝ) := hφ_cont.continuousAt.preimage_mem_nhds hU
    rcases Metric.mem_nhds_iff.mp hpre with ⟨ε, hε, hball⟩
    have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    refine ⟨φ (ε / 2), ⟨hball hmem, h3 (const_mem_principalDiag (ε / 2))⟩, ?_⟩
    intro hzero
    have h0eq : φ (ε / 2) 0 = 0 := congrFun hzero 0
    dsimp only [φ] at h0eq
    linarith
  tfae_have 4 ↔ 5 := zero_mem_derivedSet_meagreRelSet_fin_two_iff A B
  tfae_have 5 → 1 := by
    rintro ⟨s, hinj, hlim, hrel⟩
    have hfst_ne : ∀ᶠ n in Filter.atTop, (s n).1 ≠ 0 :=
      eventually_fst_ne_zero_of_tendsto_indicator_add_residualEq hB hBm hBr hinj hlim hrel
    have hsnd_ne : ∀ᶠ n in Filter.atTop, (s n).2 ≠ 0 := by
      have hinj' : Function.Injective (fun n ↦ Prod.swap (s n)) :=
        Prod.swap_injective.comp hinj
      have hlim' : Filter.Tendsto (fun n ↦ Prod.swap (s n)) Filter.atTop (𝓝 (0, 0)) :=
        ((continuous_snd.tendsto (0, 0)).comp hlim).prodMk_nhds
          ((continuous_fst.tendsto (0, 0)).comp hlim)
      have hrel' : ∀ n, (fun z ↦ (B + {(Prod.swap (s n)).1}).indicator (1 : ℝ → ℝ) z +
          (A + {(Prod.swap (s n)).2}).indicator (1 : ℝ → ℝ) z) =ᵇ
            (fun z ↦ B.indicator (1 : ℝ → ℝ) z + A.indicator (1 : ℝ → ℝ) z) := by
        intro n
        filter_upwards [hrel n] with z hz
        simpa only [Prod.fst_swap, Prod.snd_swap, add_comm] using hz
      exact eventually_fst_ne_zero_of_tendsto_indicator_add_residualEq hA hAm hAr hinj' hlim' hrel'
    rcases Filter.eventually_atTop.mp (hfst_ne.and hsnd_ne) with ⟨N, hN⟩
    let x : ℕ → Fin 2 → ℝ := fun n ↦ ![(s (n + N)).1, (s (n + N)).2]
    have hx_ne : ∀ n i, x n i ≠ 0 := by
      intro n i
      fin_cases i
      · exact (hN (n + N) (Nat.le_add_left N n)).1
      · exact (hN (n + N) (Nat.le_add_left N n)).2
    have hlim_shift : Filter.Tendsto (fun n ↦ s (n + N)) Filter.atTop (𝓝 (0, 0)) :=
      (tendsto_add_atTop_iff_nat N).mpr hlim
    have hx_lim : Filter.Tendsto x Filter.atTop (𝓝 0) := by
      refine tendsto_pi_nhds.mpr fun i ↦ ?_
      fin_cases i
      · exact (continuous_fst.tendsto (0, 0)).comp hlim_shift
      · exact (continuous_snd.tendsto (0, 0)).comp hlim_shift
    have hAc_not : ¬ IsMeagre Aᶜ := fun hm ↦ hAr (by rwa [IsMeagre, compl_compl] at hm)
    have hBc_not : ¬ IsMeagre Bᶜ := fun hm ↦ hBr (by rwa [IsMeagre, compl_compl] at hm)
    have hsim_AB : ∀ n, (⋂ i : Fin 2, (![A, B] i + {x n i})) =ᵇ (⋂ i : Fin 2, ![A, B] i) := by
      intro n
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [hrel (n + N)] with z hz
      have hpair := inter_and_compl_inter_eq_of_indicator_one_add_eq hz
      simpa only [x, Fin.forall_fin_two, Set.mem_iInter, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_inter_iff] using hpair.1
    have hsim_AcBc :
        ∀ n, (⋂ i : Fin 2, (![Aᶜ, Bᶜ] i + {x n i})) =ᵇ (⋂ i : Fin 2, ![Aᶜ, Bᶜ] i) := by
      intro n
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [hrel (n + N)] with z hz
      have hpair := inter_and_compl_inter_eq_of_indicator_one_add_eq hz
      simpa only [x, Fin.forall_fin_two, Set.mem_iInter, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_inter_iff] using hpair.2
    have hBaire_AB : ∀ i : Fin 2, BaireMeasurableSet (![A, B] i) := by
      intro i
      fin_cases i
      · exact hA
      · exact hB
    have hnotC_AB : ∀ i : Fin 2, ¬ IsMeagre (![A, B] i)ᶜ := by
      intro i
      fin_cases i
      · exact hAc_not
      · exact hBc_not
    have hBaire_AcBc : ∀ i : Fin 2, BaireMeasurableSet (![Aᶜ, Bᶜ] i) := by
      intro i
      fin_cases i
      · exact hA.compl
      · exact hB.compl
    have hnotC_AcBc : ∀ i : Fin 2, ¬ IsMeagre (![Aᶜ, Bᶜ] i)ᶜ := by
      intro i
      fin_cases i
      · simpa only [Fin.zero_eta, Matrix.cons_val_zero, compl_compl] using hAm
      · simpa only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, compl_compl] using hBm
    have hmeagre_AB : IsMeagre (A ∩ B) := by
      have hm := isMeagre_iInter_of_tendsto_zero_iInter_add_singleton_residualEq
        (by decide : 1 ≤ 2) hBaire_AB hnotC_AB hx_ne hx_lim hsim_AB
      have heq : (⋂ i : Fin 2, ![A, B] i) = A ∩ B := by
        ext z
        simp [Fin.forall_fin_two]
      rwa [heq] at hm
    have hmeagre_AcBc : IsMeagre (Aᶜ ∩ Bᶜ) := by
      have hm := isMeagre_iInter_of_tendsto_zero_iInter_add_singleton_residualEq
        (by decide : 1 ≤ 2) hBaire_AcBc hnotC_AcBc hx_ne hx_lim hsim_AcBc
      have heq : (⋂ i : Fin 2, ![Aᶜ, Bᶜ] i) = Aᶜ ∩ Bᶜ := by
        ext z
        simp [Fin.forall_fin_two]
      rwa [heq] at hm
    have hunion_res : A ∪ B ∈ residual ℝ := by
      rw [← compl_compl (A ∪ B), Set.compl_union]
      exact hmeagre_AcBc
    exact isModMeagrePartition_fin_two_iff.mpr ⟨hunion_res, hmeagre_AB⟩
  tfae_finish

/-- Variant of `meagreRelSet_fin_two_tfae` formulated directly in terms of non-meagerness of
$A$, $A^c$, $B$, and $B^c$. -/
theorem meagreRelSet_fin_two_compl_tfae
    {A B : Set ℝ} (hA : BaireMeasurableSet A) (hB : BaireMeasurableSet B)
    (hAm : ¬ IsMeagre A) (hAc : ¬ IsMeagre Aᶜ)
    (hBm : ¬ IsMeagre B) (hBc : ¬ IsMeagre Bᶜ) :
    List.TFAE
      [ IsModMeagrePartition ![A, B],
        ∃ r : ℝ, meagreRelSet ![A, B] =
          {v : Fin 2 → ℝ | ∃ (x : ℝ) (z : ℤ), v = ![x, x + r * (z : ℝ)]},
        principalDiag ℝ 2 ⊆ meagreRelSet ![A, B],
        (0 : Fin 2 → ℝ) ∈ derivedSet (meagreRelSet ![A, B]),
        ∃ s : ℕ → ℝ × ℝ,
          Function.Injective s ∧
          Filter.Tendsto s Filter.atTop (𝓝 (0, 0)) ∧
          ∀ n, (fun z ↦ (A + {(s n).1}).indicator (1 : ℝ → ℝ) z +
            (B + {(s n).2}).indicator (1 : ℝ → ℝ) z) =ᵇ
              (fun z ↦ A.indicator (1 : ℝ → ℝ) z + B.indicator (1 : ℝ → ℝ) z) ] :=
  meagreRelSet_fin_two_tfae hA hB hAm
    (fun hAr ↦ hAc (by rwa [IsMeagre, compl_compl]))
    hBm
    (fun hBr ↦ hBc (by rwa [IsMeagre, compl_compl]))

/-- If $\{A, B\}$ is a partition of $\mathbb{R}$ modulo meager sets and $B$ has the Baire property
and is neither meager nor comeager, then $\mathcal{D}(A, B) = \Delta_2 + (\{0\} \times r\mathbb{Z})$
for some $r \in \mathbb{R}$. -/
theorem exists_meagreRelSet_fin_two_eq_principalDiag_add_of_isModMeagrePartition
    {A B : Set ℝ} (hB : BaireMeasurableSet B) (hBm : ¬ IsMeagre B) (hBr : B ∉ residual ℝ)
    (hAB : IsModMeagrePartition ![A, B]) :
    ∃ r : ℝ, meagreRelSet ![A, B] =
      principalDiag ℝ 2 +
        prependZero 2 '' {y : Fin 1 → ℝ | y 0 ∈ AddSubgroup.zmultiples r} := by
  rcases exists_meagreRelSet_fin_two_eq_setOf_of_isModMeagrePartition hB hBm hBr hAB with ⟨r, hr⟩
  exact ⟨r, hr.trans (setOf_fin_two_add_mul_int_eq_principalDiag_add_prependZero r)⟩

/-- For Baire-measurable subsets $A, B \subseteq \mathbb{R}$ each of which is neither meager nor
comeager, $\{A, B\}$ is a partition of $\mathbb{R}$ modulo meager sets if and only if
$\mathcal{D}(A, B) = \Delta_2 + (\{0\} \times r\mathbb{Z})$ for some $r \in \mathbb{R}$. -/
theorem isModMeagrePartition_fin_two_iff_exists_eq_principalDiag_add_prependZero
    {A B : Set ℝ} (hA : BaireMeasurableSet A) (hB : BaireMeasurableSet B)
    (hAm : ¬ IsMeagre A) (hAr : A ∉ residual ℝ)
    (hBm : ¬ IsMeagre B) (hBr : B ∉ residual ℝ) :
    IsModMeagrePartition ![A, B] ↔
      ∃ r : ℝ, meagreRelSet ![A, B] =
        principalDiag ℝ 2 +
          prependZero 2 '' {y : Fin 1 → ℝ | y 0 ∈ AddSubgroup.zmultiples r} := by
  have htfae := meagreRelSet_fin_two_tfae hA hB hAm hAr hBm hBr
  have h12 : IsModMeagrePartition ![A, B] ↔
      ∃ r : ℝ, meagreRelSet ![A, B] =
        {v : Fin 2 → ℝ | ∃ (x : ℝ) (z : ℤ), v = ![x, x + r * (z : ℝ)]} :=
    htfae.out 1 2
  exact h12.trans (exists_congr fun r ↦ by
    rw [setOf_fin_two_add_mul_int_eq_principalDiag_add_prependZero])

end TwoDimensionalCharacterization

/-! ### 4. Intended-domain witnesses: $r = 0$, $r = 3 > 0$, and non-partition -/

section Witnesses

private lemma not_mem_meagreStabilizer_Ici_zero_of_pos {x : ℝ} (hx : 0 < x) :
    x ∉ meagreStabilizer (Set.Ici (0 : ℝ)) := by
  intro hmem
  rw [mem_meagreStabilizer_iff] at hmem
  have hIoo_meagre : IsMeagre (Set.Ioo (0 : ℝ) x) := by
    rw [IsMeagre]
    filter_upwards [Filter.eventuallyEqSet_iff.mp hmem] with z hz ⟨hz0, hzx⟩
    have hz_in : z ∈ Set.Ici (0 : ℝ) := hz0.le
    have hz_shift : z ∈ Set.Ici (0 : ℝ) + {x} := hz.mpr hz_in
    rw [mem_add_singleton_iff, Set.mem_Ici] at hz_shift
    linarith
  exact not_isMeagre_of_isOpen isOpen_Ioo ⟨x / 2, by linarith, by linarith⟩ hIoo_meagre

/-- The translation stabilizer modulo meager sets of the closed half-line $[0, \infty) \subseteq
\mathbb{R}$ is the trivial subgroup $\{0\}$. -/
theorem meagreStabilizer_Ici_zero :
    meagreStabilizer (Set.Ici (0 : ℝ)) = {0} := by
  ext x
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rcases lt_trichotomy x 0 with hneg | hzero | hpos
    · exact (not_mem_meagreStabilizer_Ici_zero_of_pos (neg_pos.mpr hneg)
        (neg_mem_meagreStabilizer hx)).elim
    · exact hzero
    · exact (not_mem_meagreStabilizer_Ici_zero_of_pos hpos hx).elim
  · rintro rfl
    exact zero_mem_meagreStabilizer _

/-- Concrete witness for the $r = 0$ regime: on $A = (-\infty, 0)$ and $B = [0, \infty)$, both sets
have the Baire property and are neither meager nor comeager, $\{A, B\}$ partitions $\mathbb{R}$
modulo meager sets, and $\mathcal{D}(A, B) = \Delta_2 = \{(x, x + 0 \cdot z) : x \in \mathbb{R},\,
z \in \mathbb{Z}\}$. -/
theorem halfLineTwoSetWitness :
    BaireMeasurableSet (Set.Iio (0 : ℝ)) ∧
      BaireMeasurableSet (Set.Ici (0 : ℝ)) ∧
      ¬ IsMeagre (Set.Iio (0 : ℝ)) ∧
      Set.Iio (0 : ℝ) ∉ residual ℝ ∧
      ¬ IsMeagre (Set.Ici (0 : ℝ)) ∧
      Set.Ici (0 : ℝ) ∉ residual ℝ ∧
      IsModMeagrePartition ![Set.Iio (0 : ℝ), Set.Ici 0] ∧
      meagreRelSet ![Set.Iio (0 : ℝ), Set.Ici 0] = principalDiag ℝ 2 ∧
      meagreRelSet ![Set.Iio (0 : ℝ), Set.Ici 0] =
        {v : Fin 2 → ℝ | ∃ (x : ℝ) (z : ℤ), v = ![x, x + 0 * (z : ℝ)]} := by
  have hA : BaireMeasurableSet (Set.Iio (0 : ℝ)) := isOpen_Iio.baireMeasurableSet
  have hB : BaireMeasurableSet (Set.Ici (0 : ℝ)) := by
    rw [← Set.compl_Iio]
    exact hA.compl
  have hAm : ¬ IsMeagre (Set.Iio (0 : ℝ)) :=
    not_isMeagre_of_isOpen isOpen_Iio ⟨-1, by norm_num⟩
  have hBm : ¬ IsMeagre (Set.Ici (0 : ℝ)) := fun hm ↦
    not_isMeagre_of_isOpen isOpen_Ioi ⟨1, zero_lt_one⟩ (hm.mono Set.Ioi_subset_Ici_self)
  have hAr : Set.Iio (0 : ℝ) ∉ residual ℝ := fun hres ↦ by
    have hm : IsMeagre (Set.Ici (0 : ℝ)) := by
      rwa [IsMeagre, Set.compl_Ici]
    exact hBm hm
  have hBr : Set.Ici (0 : ℝ) ∉ residual ℝ := fun hres ↦ by
    have hm : IsMeagre (Set.Iio (0 : ℝ)) := by
      rwa [IsMeagre, Set.compl_Iio]
    exact hAm hm
  have hpart : IsModMeagrePartition ![Set.Iio (0 : ℝ), Set.Ici 0] := by
    rw [isModMeagrePartition_fin_two_iff_residualEq_compl, Set.compl_Ici]
  have hrel_diag : meagreRelSet ![Set.Iio (0 : ℝ), Set.Ici 0] = principalDiag ℝ 2 := by
    ext v
    rw [hpart.mem_meagreRelSet_fin_two_iff_sub_mem_meagreStabilizer, meagreStabilizer_Ici_zero,
      Set.mem_singleton_iff, sub_eq_zero, mem_principalDiag_iff]
    refine ⟨fun hv ↦ ⟨v 0, ?_⟩, ?_⟩
    · ext i
      fin_cases i
      · rfl
      · exact hv.symm
    · rintro ⟨x, rfl⟩
      rfl
  have hrel_zero : meagreRelSet ![Set.Iio (0 : ℝ), Set.Ici 0] =
      {v : Fin 2 → ℝ | ∃ (x : ℝ) (z : ℤ), v = ![x, x + 0 * (z : ℝ)]} := by
    rw [hrel_diag]
    ext v
    rw [mem_principalDiag_iff, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      refine ⟨x, 0, ?_⟩
      ext i
      fin_cases i <;> simp
    · rintro ⟨x, z, rfl⟩
      refine ⟨x, ?_⟩
      ext i
      fin_cases i <;> simp
  exact ⟨hA, hB, hAm, hAr, hBm, hBr, hpart, hrel_diag, hrel_zero⟩

/-- The single-set translation stabilizer modulo meager sets of the 3-periodic set
$\{x \in \mathbb{R} : \lfloor x \rfloor \in 3\mathbb{Z}\}$ equals $3\mathbb{Z}$. -/
theorem meagreStabilizer_floorModThreeSet_zero :
    meagreStabilizer (floorModThreeSet {0}) =
      (AddSubgroup.zmultiples (3 : ℝ) : Set ℝ) := by
  ext t
  refine ⟨fun ht ↦ ?_, mem_meagreStabilizer_floorModThreeSet_of_mem_zmultiples {0}⟩
  have hind : (floorModThreeSet {0} + {t}).indicator (1 : ℝ → ℝ) =ᵇ
      (floorModThreeSet {0} + {(0 : ℝ)}).indicator (1 : ℝ → ℝ) := by
    rw [add_singleton_zero]
    exact residualEq_iff_indicator_one_residualEq.mp (mem_meagreStabilizer_iff.mp ht)
  have htwo := indicator_floorModThreeSet_zero_add_residualEq_iff.mp (hind.add hind)
  rcases htwo with ⟨h, -⟩ | ⟨h, -⟩ <;> simpa only [sub_zero, SetLike.mem_coe] using h

/-- Concrete witness for the periodic $r > 0$ regime ($r = 3$): on
$A = \mathrm{floorModThreeSet}\,\{0\}$ and $B = \mathrm{floorModThreeSet}\,\{1, 2\}$, both sets have
the Baire property and are neither meager nor comeager, $\{A, B\}$ partitions $\mathbb{R}$ modulo
meager sets, and $\mathcal{D}(A, B) = \{(x, x + 3 z) : x \in \mathbb{R},\, z \in \mathbb{Z}\}$
(strictly larger than $\Delta_2$). -/
theorem periodicModThreeTwoSetWitness :
    BaireMeasurableSet (floorModThreeSet {0}) ∧
      BaireMeasurableSet (floorModThreeSet {1, 2}) ∧
      ¬ IsMeagre (floorModThreeSet {0}) ∧
      floorModThreeSet {0} ∉ residual ℝ ∧
      ¬ IsMeagre (floorModThreeSet {1, 2}) ∧
      floorModThreeSet {1, 2} ∉ residual ℝ ∧
      IsModMeagrePartition ![floorModThreeSet {0}, floorModThreeSet {1, 2}] ∧
      meagreRelSet ![floorModThreeSet {0}, floorModThreeSet {1, 2}] =
        {v : Fin 2 → ℝ | ∃ (x : ℝ) (z : ℤ), v = ![x, x + 3 * (z : ℝ)]} ∧
      meagreRelSet ![floorModThreeSet {0}, floorModThreeSet {1, 2}] ≠ principalDiag ℝ 2 := by
  have hA : BaireMeasurableSet (floorModThreeSet {0}) :=
    example3AFamily_zero ▸ baireMeasurableSet_example3AFamily 0
  have hB : BaireMeasurableSet (floorModThreeSet {1, 2}) :=
    example3AFamily_one ▸ baireMeasurableSet_example3AFamily 1
  have hAm : ¬ IsMeagre (floorModThreeSet {0}) :=
    example3AFamily_zero ▸ not_isMeagre_example3AFamily 0
  have hAr : floorModThreeSet {0} ∉ residual ℝ :=
    example3AFamily_zero ▸ example3AFamily_notMem_residual 0
  have hBm : ¬ IsMeagre (floorModThreeSet {1, 2}) :=
    example3AFamily_one ▸ not_isMeagre_example3AFamily 1
  have hBr : floorModThreeSet {1, 2} ∉ residual ℝ :=
    example3AFamily_one ▸ example3AFamily_notMem_residual 1
  have hpart : IsModMeagrePartition ![floorModThreeSet {0}, floorModThreeSet {1, 2}] := by
    rw [isModMeagrePartition_fin_two_iff]
    refine ⟨?_, ?_⟩
    · have hunion : floorModThreeSet {0} ∪ floorModThreeSet {1, 2} = Set.univ := by
        rw [← floorModThreeSet_union, Set.singleton_union, floorModThreeSet_zero_one_two]
      rw [hunion]
      exact Filter.univ_mem
    · have h12 : floorModThreeSet {1, 2} =
          modThreePartitionFamily 2 ∪ modThreePartitionFamily 0 := by
        rw [← example3BFamily_two, example3BFamily_two_eq_union]
      have h0 : floorModThreeSet {0} = modThreePartitionFamily 1 :=
        modThreePartitionFamily_one.symm
      rw [h0, h12, Set.inter_union_distrib_left]
      have hdisj := (isModMeagrePartition_iff.mp isModMeagrePartition_modThreePartitionFamily).2
      exact (hdisj (by decide : (1 : Fin 3) ≠ 2)).union (hdisj (by decide : (1 : Fin 3) ≠ 0))
  have hstabB : meagreStabilizer (floorModThreeSet {1, 2}) =
      (AddSubgroup.zmultiples (3 : ℝ) : Set ℝ) := by
    have hABc : floorModThreeSet {0} =ᵇ (floorModThreeSet {1, 2})ᶜ :=
      isModMeagrePartition_fin_two_iff_residualEq_compl.mp hpart
    rw [← meagreStabilizer_compl (floorModThreeSet {1, 2}),
      ← meagreStabilizer_congr hABc, meagreStabilizer_floorModThreeSet_zero]
  have hrel : meagreRelSet ![floorModThreeSet {0}, floorModThreeSet {1, 2}] =
      {v : Fin 2 → ℝ | ∃ (x : ℝ) (z : ℤ), v = ![x, x + 3 * (z : ℝ)]} := by
    rw [setOf_fin_two_add_mul_int_eq_principalDiag_add_prependZero]
    ext v
    rw [hpart.mem_meagreRelSet_fin_two_iff_sub_mem_meagreStabilizer, hstabB,
      mem_principalDiag_add_image_prependZero_iff (by decide : 1 ≤ 2)]
    simp only [Set.mem_ofPred_eq, tailFamily_apply]
    rfl
  have hne_diag : meagreRelSet ![floorModThreeSet {0}, floorModThreeSet {1, 2}] ≠
      principalDiag ℝ 2 := by
    intro hdiag
    have hmem : (![(0 : ℝ), 3] : Fin 2 → ℝ) ∈
        meagreRelSet ![floorModThreeSet {0}, floorModThreeSet {1, 2}] := by
      rw [hrel, Set.mem_ofPred_eq]
      exact ⟨0, 1, by ext i; fin_cases i <;> norm_num⟩
    rw [hdiag, mem_principalDiag_iff] at hmem
    rcases hmem with ⟨x, hx⟩
    have hx0 : x = 0 := congrFun hx 0
    have hx1 : x = 3 := congrFun hx 1
    linarith
  exact ⟨hA, hB, hAm, hAr, hBm, hBr, hpart, hrel, hne_diag⟩

/-- Concrete negative witness: on $A = (0, 1)$ and $B = (1, 2)$, both sets have the Baire property
and are neither meager nor comeager in $\mathbb{R}$, whereas $\{A, B\}$ is not a partition of
$\mathbb{R}$ modulo meager sets, $\Delta_2 \not\subseteq \mathcal{D}(A, B)$, and
$(0, 0) \notin \mathcal{D}(A, B)'$. -/
theorem disjointIntervalsTwoSetWitness :
    BaireMeasurableSet (Set.Ioo (0 : ℝ) 1) ∧
      BaireMeasurableSet (Set.Ioo (1 : ℝ) 2) ∧
      ¬ IsMeagre (Set.Ioo (0 : ℝ) 1) ∧
      Set.Ioo (0 : ℝ) 1 ∉ residual ℝ ∧
      ¬ IsMeagre (Set.Ioo (1 : ℝ) 2) ∧
      Set.Ioo (1 : ℝ) 2 ∉ residual ℝ ∧
      ¬ IsModMeagrePartition ![Set.Ioo (0 : ℝ) 1, Set.Ioo 1 2] ∧
      ¬ principalDiag ℝ 2 ⊆ meagreRelSet ![Set.Ioo (0 : ℝ) 1, Set.Ioo 1 2] ∧
      (0 : Fin 2 → ℝ) ∉ derivedSet (meagreRelSet ![Set.Ioo (0 : ℝ) 1, Set.Ioo 1 2]) := by
  have hA : BaireMeasurableSet (Set.Ioo (0 : ℝ) 1) := isOpen_Ioo.baireMeasurableSet
  have hB : BaireMeasurableSet (Set.Ioo (1 : ℝ) 2) := isOpen_Ioo.baireMeasurableSet
  have hAm : ¬ IsMeagre (Set.Ioo (0 : ℝ) 1) :=
    not_isMeagre_of_isOpen isOpen_Ioo ⟨1 / 2, by norm_num⟩
  have hAr : Set.Ioo (0 : ℝ) 1 ∉ residual ℝ := fun hres ↦ by
    have hm : IsMeagre (Set.Ioo (0 : ℝ) 1)ᶜ := by rwa [IsMeagre, compl_compl]
    have hsub : Set.Ioi (1 : ℝ) ⊆ (Set.Ioo (0 : ℝ) 1)ᶜ := fun z hz hmem ↦ by
      linarith [Set.mem_Ioi.mp hz, hmem.2]
    exact not_isMeagre_of_isOpen isOpen_Ioi ⟨2, by norm_num⟩ (hm.mono hsub)
  have hBm : ¬ IsMeagre (Set.Ioo (1 : ℝ) 2) :=
    not_isMeagre_of_isOpen isOpen_Ioo ⟨3 / 2, by norm_num⟩
  have hBr : Set.Ioo (1 : ℝ) 2 ∉ residual ℝ := fun hres ↦ by
    have hm : IsMeagre (Set.Ioo (1 : ℝ) 2)ᶜ := by rwa [IsMeagre, compl_compl]
    have hsub : Set.Iio (1 : ℝ) ⊆ (Set.Ioo (1 : ℝ) 2)ᶜ := fun z hz hmem ↦ by
      linarith [Set.mem_Iio.mp hz, hmem.1]
    exact not_isMeagre_of_isOpen isOpen_Iio ⟨0, zero_lt_one⟩ (hm.mono hsub)
  have hnot_part : ¬ IsModMeagrePartition ![Set.Ioo (0 : ℝ) 1, Set.Ioo 1 2] := by
    intro hpart
    have hunion : Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 2 ∈ residual ℝ :=
      (isModMeagrePartition_fin_two_iff.mp hpart).1
    have hm : IsMeagre (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 2)ᶜ := by
      rwa [IsMeagre, compl_compl]
    have hsub : Set.Iio (0 : ℝ) ⊆ (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 2)ᶜ := fun z hz hmem ↦ by
      have hz0 : z < 0 := Set.mem_Iio.mp hz
      rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    exact not_isMeagre_of_isOpen isOpen_Iio ⟨-1, by norm_num⟩ (hm.mono hsub)
  have htfae := meagreRelSet_fin_two_tfae hA hB hAm hAr hBm hBr
  have h31 : principalDiag ℝ 2 ⊆ meagreRelSet ![Set.Ioo (0 : ℝ) 1, Set.Ioo 1 2] ↔
      IsModMeagrePartition ![Set.Ioo (0 : ℝ) 1, Set.Ioo 1 2] :=
    htfae.out 3 1
  have h41 : (0 : Fin 2 → ℝ) ∈ derivedSet (meagreRelSet ![Set.Ioo (0 : ℝ) 1, Set.Ioo 1 2]) ↔
      IsModMeagrePartition ![Set.Ioo (0 : ℝ) 1, Set.Ioo 1 2] :=
    htfae.out 4 1
  exact ⟨hA, hB, hAm, hAr, hBm, hBr, hnot_part, mt h31.mp hnot_part, mt h41.mp hnot_part⟩

end Witnesses

end Papers.arxiv_2607_23113

end
