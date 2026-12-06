module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joe Fox, Thomas Garrity, "The Natural
   Extension for the Triangle Map (a Multi-dimensional Continued Fraction) with An Internal
   Symmetry from Young Conjugation", arXiv:2606.28014 (v2), https://arxiv.org/abs/2606.28014.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Papers.arxiv_2606_28014.HomogeneousMap

/-!
# Young Conjugation and Partition Bridge for the Triangle Map

Formalization of Sections 3 and 8.1 of Joe Fox and Thomas Garrity,
*The Natural Extension for the Triangle Map (a Multi-dimensional Continued Fraction) with An
Internal Symmetry from Young Conjugation* (`arXiv:2606.28014v2`,
`Garrity-Fox_Tree_Structure.tex`, lines 197–225 and 1206–1277).

## Main declarations

- **Homogeneous Young conjugation** (Section 8.1): `youngConj`, `youngConjLinearEquiv`,
  `youngConjContinuousLinearEquiv`, `youngConj_youngConj`, `sum_mul_youngConj`,
  `contDiff_youngConj`, `contDiffOn_youngConj_partSpace`, `youngConj_mem_partSpace`,
  `bijOn_youngConj_partSpace`, `youngConjPartSpaceEquiv`, `youngConjPartSpaceHomeomorph`,
  `youngFixed`, `mem_youngFixed_iff`, `nonempty_youngFixed`,
  `youngFixed_sourceFormula_counterexample`.
- **Young diagram and integer partition bridge** (Sections 3 and 8.1):
  `rowLensOfPair`, `youngDiagramOfPair`, `youngConjNat`, `card_youngDiagramOfPair`,
  `transpose_youngDiagramOfPair`, `rowLens_youngDiagramOfPair`, `natCast_mem_partSpace`,
  `natCast_mem_partSpace_iff`, `youngConjNat_strictAnti`, `youngConjNat_pos`,
  `youngConjNat_youngConjNat`, `sum_mul_youngConjNat`, `youngConjNat_partition_iff`,
  `youngConjNat_eq_iff`, `youngConj_natCast`, `youngDiagramOfPair_example_27`.

## Source correspondence

Compiled `Garrity-Fox_Tree_Structure.tex` (`arXiv:2606.28014v2`, Sections 3 and 8.1, lines 197–225
and 1206–1277):
- Section 3 (lines 197–225) and Section 8.1 (lines 1208–1277): integer
  partitions $(\overline{\lambda}) \times [\overline{k}] \vdash N$ and Young shapes, concrete
  conjugate pair $(5, 3, 1) \times [2, 4, 5] \mapsto (11, 6, 2) \times [1, 2, 2]$ of $27$,
  homogeneous Young conjugation $\mathcal{Y}$, self-duality on $\mathcal{P}_m(N)$, and fixed locus
  $\mathcal{F}$.

## Formalization notes

- `Garrity-Fox_Tree_Structure.tex` (`arXiv:2606.28014v2`, lines 1271–1272): Proposition 8.3
  already prints the corrected trailing summands $k_m$ and $k_{m-1}$ in
  $\lambda_0 = k_0 + \ldots + k_m$ and $\lambda_1 = k_0 + \ldots + k_{m-1}$ (fixing an earlier
  draft typo that printed $\lambda_m$ and $\lambda_{m-1}$, which only remains in the commented-out
  `\iffalse` block at lines 288–289). `mem_youngFixed_iff` formalizes Proposition 8.3 directly,
  and `youngFixed_sourceFormula_counterexample` is retained as a historical witness.
-/

public section

namespace Papers.arxiv_2606_28014

open scoped BigOperators ContDiff

section HomogeneousYoung

/-- The homogeneous Young conjugation map $\mathcal{Y}$ on $\mathbb{R}^{m+1} \times
\mathbb{R}^{m+1}$, sending $(\lambda, k)$ to $(\mu, l)$ with $\mu_i = \sum_{j=0}^{m-i} k_j$,
$l_0 = \lambda_m$, and $l_{j+1} = \lambda_{m-1-j} - \lambda_{m-j}$. -/
def youngConj (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
  (fun i ↦ ∑ j : Fin (m + 1), if j.val ≤ m - i.val then p.2 j else 0,
   Fin.cases (p.1 (Fin.last m))
     (fun j : Fin m ↦ p.1 ⟨m - 1 - j.val, by omega⟩ - p.1 ⟨m - j.val, by omega⟩))

lemma youngConj_def (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    youngConj m p =
      (fun i ↦ ∑ j : Fin (m + 1), if j.val ≤ m - i.val then p.2 j else 0,
       Fin.cases (p.1 (Fin.last m))
         (fun j : Fin m ↦ p.1 ⟨m - 1 - j.val, by omega⟩ - p.1 ⟨m - j.val, by omega⟩)) := by rfl

@[simp, grind =]
lemma youngConj_fst_apply (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ))
    (i : Fin (m + 1)) :
    (youngConj m p).1 i = ∑ j : Fin (m + 1), if j.val ≤ m - i.val then p.2 j else 0 := by rfl

@[simp, grind =]
lemma youngConj_snd_zero (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (youngConj m p).2 0 = p.1 (Fin.last m) := by simp [youngConj]

@[simp, grind =]
lemma youngConj_snd_succ (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) (j : Fin m) :
    (youngConj m p).2 j.succ =
      p.1 ⟨m - 1 - j.val, by omega⟩ - p.1 ⟨m - j.val, by omega⟩ := by simp [youngConj]

lemma youngConj_fst_zero (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (youngConj m p).1 0 = ∑ j : Fin (m + 1), p.2 j := by
  rw [youngConj_fst_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.val ≤ m := Nat.le_of_lt_succ j.isLt
  simp only [Fin.val_zero, Nat.sub_zero, hj, ite_true]

lemma youngConj_fst_last (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (youngConj m p).1 (Fin.last m) = p.2 0 := by
  rw [youngConj_fst_apply]
  refine (Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hj])
    (fun h0 ↦ (h0 (Finset.mem_univ _)).elim)).trans (by simp)

lemma youngConj_snd_last (m : ℕ) [NeZero m]
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (youngConj m p).2 (Fin.last m) = p.1 0 - p.1 (idx1 m) := by
  have hm : 0 < m := NeZero.pos m
  let r : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have hr : Fin.last m = r.succ := Fin.ext (by simp [r, Nat.sub_add_cancel hm])
  rw [hr, youngConj_snd_succ]
  have h0 : (⟨m - 1 - r.val, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by dsimp [r]; omega)
  have h1 : (⟨m - r.val, by omega⟩ : Fin (m + 1)) = idx1 m :=
    Fin.ext (by dsimp [r]; simp [val_idx1]; omega)
  rw [h0, h1]

private lemma sum_le_youngConj_snd {m : ℕ} (lam : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    ∑ j : Fin (m + 1),
      (if j.val ≤ m - i.val then
        Fin.cases (lam (Fin.last m))
          (fun r : Fin m ↦ lam ⟨m - 1 - r.val, by omega⟩ - lam ⟨m - r.val, by omega⟩) j
       else 0) = lam i := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.zero_le, ite_true, Fin.cases_zero, Fin.val_succ, Fin.cases_succ]
  let f : ℕ → ℝ := fun t ↦ if ht : t ≤ m then lam ⟨m - t, by omega⟩ else 0
  have hsplit :
      ∑ r : Fin m, (if r.val + 1 ≤ m - i.val then
          lam ⟨m - 1 - r.val, by omega⟩ - lam ⟨m - r.val, by omega⟩ else 0) =
        ∑ r : Fin m, (if r.val < m - i.val then f (r.val + 1) - f r.val else 0) :=
    Finset.sum_congr rfl fun r _ ↦ by
      by_cases hr : r.val + 1 ≤ m - i.val
      · have h1 : r.val < m - i.val := by omega
        have hle1 : r.val + 1 ≤ m := by omega
        have hle0 : r.val ≤ m := by omega
        simp only [hr, ite_true, h1, f]; split_ifs
        congr 2; exact Fin.ext (by dsimp; omega)
      · simp [hr, show ¬ r.val < m - i.val by omega]
  rw [hsplit, Fin.sum_univ_eq_sum_range (fun t ↦ if t < m - i.val then f (t + 1) - f t else 0) m,
    ← Finset.sum_filter,
    show (Finset.range m).filter (· < m - i.val) = Finset.range (m - i.val) from by
      ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega,
    Finset.sum_range_sub f (m - i.val)]
  have hfi : f (m - i.val) = lam i := by
    dsimp [f]; split_ifs with h
    · exact congrArg lam (Fin.ext (by dsimp; omega))
    · exact (h (Nat.sub_le m i.val)).elim
  have hf0 : f 0 = lam (Fin.last m) := by dsimp [f]; exact congrArg lam (Fin.ext rfl)
  rw [hfi, hf0]; ring

/-- Homogeneous Young conjugation is an involution: $\mathcal{Y}(\mathcal{Y}(p)) = p$. -/
@[simp]
theorem youngConj_youngConj (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    youngConj m (youngConj m p) = p := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simpa [youngConj] using sum_le_youngConj_snd p.1 i
  · refine Fin.cases (by rw [youngConj_snd_zero, youngConj_fst_last]) (fun j ↦ ?_) i
    rw [youngConj_snd_succ, youngConj_fst_apply, youngConj_fst_apply, ← Finset.sum_sub_distrib]
    have hdiff : ∀ r : Fin (m + 1),
        (if r.val ≤ m - (m - 1 - j.val) then p.2 r else 0) -
          (if r.val ≤ m - (m - j.val) then p.2 r else 0) =
          if r = j.succ then p.2 r else 0 := fun r ↦ by
      rw [show m - (m - 1 - j.val) = j.val + 1 by omega, show m - (m - j.val) = j.val by omega]
      by_cases hr : r = j.succ
      · subst hr; simp
      · have hv : r.val ≠ j.val + 1 := fun heq ↦ hr (Fin.ext (by simp [heq]))
        by_cases hle : r.val ≤ j.val <;>
          simp [hr, hle, show r.val ≤ j.val + 1 ↔ r.val ≤ j.val by omega]
    simp_rw [hdiff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Homogeneous Young conjugation as an $\mathbb{R}$-linear equivalence on
$\mathbb{R}^{m+1} \times \mathbb{R}^{m+1}$. -/
def youngConjLinearEquiv (m : ℕ) :
    ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) ≃ₗ[ℝ]
      ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) where
  toFun := youngConj m
  invFun := youngConj m
  left_inv := youngConj_youngConj m
  right_inv := youngConj_youngConj m
  map_add' p q := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp only [youngConj_fst_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    · refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [sub_add_sub_comm]
  map_smul' c p := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp only [youngConj_fst_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    · refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [mul_sub]

@[simp, grind =]
lemma youngConjLinearEquiv_apply (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    youngConjLinearEquiv m p = youngConj m p := by rfl

@[simp]
lemma youngConjLinearEquiv_symm (m : ℕ) :
    (youngConjLinearEquiv m).symm = youngConjLinearEquiv m := by rfl

/-- Continuity of homogeneous Young conjugation on $\mathbb{R}^{m+1} \times \mathbb{R}^{m+1}$. -/
theorem continuous_youngConj (m : ℕ) : Continuous (youngConj m) := by
  refine Continuous.prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_)
  · classical
    have hsum : ∀ s : Finset (Fin (m + 1)), Continuous fun p :
        (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦
          ∑ j ∈ s, if j.val ≤ m - i.val then p.2 j else 0 := fun s ↦ by
      induction s using Finset.induction with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          by_cases hai : a.val ≤ m - i.val
          · simp only [hai, ite_true]
            exact (by fun_prop : Continuous fun p :
              (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦ p.2 a).add ih
          · simp only [hai, ite_false, zero_add]; exact ih
    exact hsum Finset.univ
  · refine Fin.cases (by simp only [Fin.cases_zero]; fun_prop)
      (fun j ↦ by simp only [Fin.cases_succ]; fun_prop) i

/-- Homogeneous Young conjugation as a continuous linear equivalence (ambient linear
diffeomorphism) on $\mathbb{R}^{m+1} \times \mathbb{R}^{m+1}$. -/
def youngConjContinuousLinearEquiv (m : ℕ) :
    ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) ≃L[ℝ]
      ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) where
  toLinearEquiv := youngConjLinearEquiv m
  continuous_toFun := continuous_youngConj m
  continuous_invFun := continuous_youngConj m

@[simp, grind =]
lemma youngConjContinuousLinearEquiv_apply (m : ℕ)
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    youngConjContinuousLinearEquiv m p = youngConj m p := by rfl

@[simp]
lemma youngConjContinuousLinearEquiv_symm (m : ℕ) :
    (youngConjContinuousLinearEquiv m).symm = youngConjContinuousLinearEquiv m :=
  ContinuousLinearEquiv.coe_inj.mp rfl

/-- Homogeneous Young conjugation is $C^n$ (in particular $C^\infty$ and analytic) on
$\mathbb{R}^{m+1} \times \mathbb{R}^{m+1}$. -/
theorem contDiff_youngConj (m : ℕ) (n : WithTop ℕ∞) : ContDiff ℝ n (youngConj m) :=
  (youngConjContinuousLinearEquiv m).contDiff

/-- Homogeneous Young conjugation is $C^n$ on $\mathcal{P}_m(N)$. -/
theorem contDiffOn_youngConj_partSpace (m : ℕ) (N : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (youngConj m) (partSpace m N) :=
  (contDiff_youngConj m n).contDiffOn

/-- Homogeneous Young conjugation preserves the pairing $\sum_{i=0}^m \lambda_i k_i$. -/
theorem sum_mul_youngConj (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    ∑ i : Fin (m + 1), (youngConj m p).1 i * (youngConj m p).2 i =
      ∑ i : Fin (m + 1), p.1 i * p.2 i := by
  simp_rw [youngConj_fst_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum :
      ∑ i : Fin (m + 1), (if j.val ≤ m - i.val then p.2 j else 0) * (youngConj m p).2 i =
        p.2 j * ∑ i : Fin (m + 1), if i.val ≤ m - j.val then (youngConj m p).2 i else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [show j.val ≤ m - i.val ↔ i.val ≤ m - j.val by omega]
    split_ifs <;> ring
  rw [hsum, ← youngConj_fst_apply, youngConj_youngConj, mul_comm]

/-- If all coordinates of $p.2$ are positive, then $(\mathcal{Y}(p)).1 \in \triangle(m)$. -/
theorem youngConj_fst_mem_triCone {m : ℕ} {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)}
    (hp : ∀ i, 0 < p.2 i) : (youngConj m p).1 ∈ triCone m := by
  rw [mem_triCone_iff_succ]
  refine ⟨fun i ↦ ?_, by rw [youngConj_fst_last]; exact hp 0⟩
  have hsucc :
      (youngConj m p).1 i.castSucc =
        (youngConj m p).1 i.succ + p.2 ⟨m - i.val, by omega⟩ := by
    simp only [youngConj_fst_apply, Fin.val_castSucc, Fin.val_succ]
    let t : Fin (m + 1) := ⟨m - i.val, by omega⟩
    have hpt :
        ∀ j : Fin (m + 1),
          (if j.val ≤ m - i.val then p.2 j else 0) =
            (if j.val ≤ m - (i.val + 1) then p.2 j else 0) +
              if j = t then p.2 j else 0 := fun j ↦ by
      by_cases hj : j = t
      · subst hj; simp [t, show ¬ (m - i.val) ≤ m - (i.val + 1) by omega]
      · have hv : j.val ≠ m - i.val := fun heq ↦ hj (Fin.ext (by simp [t, heq]))
        simp [hj, show j.val ≤ m - i.val ↔ j.val ≤ m - (i.val + 1) by omega]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rfl
  rw [hsucc]
  exact lt_add_of_pos_right _ (hp _)

/-- If $p.1 \in \triangle(m)$, then all coordinates of $(\mathcal{Y}(p)).2$ are positive. -/
theorem youngConj_snd_pos {m : ℕ} {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)}
    (hp : p.1 ∈ triCone m) (j : Fin (m + 1)) : 0 < (youngConj m p).2 j := by
  rw [mem_triCone_iff] at hp
  refine Fin.cases (by rw [youngConj_snd_zero]; exact hp.2) (fun r ↦ ?_) j
  rw [youngConj_snd_succ, sub_pos]
  exact hp.1 (Fin.lt_def.mpr (by dsimp; omega))

/-- Homogeneous Young conjugation maps $\mathcal{P}_m(N)$ into itself. -/
theorem youngConj_mem_partSpace {m : ℕ} {N : ℝ} {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)}
    (hp : p ∈ partSpace m N) : youngConj m p ∈ partSpace m N := by
  rw [mem_partSpace_iff] at hp ⊢
  exact ⟨youngConj_fst_mem_triCone hp.2.1, youngConj_snd_pos hp.1,
    (sum_mul_youngConj m p).trans hp.2.2⟩

/-- Membership invariance of $\mathcal{P}_m(N)$ under $\mathcal{Y}$. -/
@[grind =]
theorem youngConj_mem_partSpace_iff {m : ℕ} {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    youngConj m p ∈ partSpace m N ↔ p ∈ partSpace m N :=
  ⟨fun h ↦ youngConj_youngConj m p ▸ youngConj_mem_partSpace h, youngConj_mem_partSpace⟩

/-- Homogeneous Young conjugation is a bijection $\mathcal{P}_m(N) \to \mathcal{P}_m(N)$. -/
theorem bijOn_youngConj_partSpace (m : ℕ) (N : ℝ) :
    Set.BijOn (youngConj m) (partSpace m N) (partSpace m N) :=
  ⟨fun _ ↦ youngConj_mem_partSpace,
    fun _ _ _ _ h ↦ by simpa using congrArg (youngConj m) h,
    fun y hy ↦ ⟨youngConj m y, youngConj_mem_partSpace hy, youngConj_youngConj m y⟩⟩

/-- The restriction of $\mathcal{Y}$ to $\mathcal{P}_m(N)$ as an involution equivalence. -/
def youngConjPartSpaceEquiv (m : ℕ) (N : ℝ) : partSpace m N ≃ partSpace m N where
  toFun p := ⟨youngConj m p.1, youngConj_mem_partSpace p.2⟩
  invFun p := ⟨youngConj m p.1, youngConj_mem_partSpace p.2⟩
  left_inv p := Subtype.ext (youngConj_youngConj m p.1)
  right_inv p := Subtype.ext (youngConj_youngConj m p.1)

@[simp, grind =]
lemma youngConjPartSpaceEquiv_apply (m : ℕ) (N : ℝ) (p : partSpace m N) :
    (youngConjPartSpaceEquiv m N p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) =
      youngConj m p.1 := by rfl

@[simp]
lemma youngConjPartSpaceEquiv_symm (m : ℕ) (N : ℝ) :
    (youngConjPartSpaceEquiv m N).symm = youngConjPartSpaceEquiv m N := by rfl

/-- The restriction of $\mathcal{Y}$ to $\mathcal{P}_m(N)$ as a self-homeomorphism. -/
def youngConjPartSpaceHomeomorph (m : ℕ) (N : ℝ) : partSpace m N ≃ₜ partSpace m N where
  toEquiv := youngConjPartSpaceEquiv m N
  continuous_toFun := (continuous_youngConj m).comp continuous_subtype_val |>.subtype_mk _
  continuous_invFun := (continuous_youngConj m).comp continuous_subtype_val |>.subtype_mk _

@[simp, grind =]
lemma youngConjPartSpaceHomeomorph_apply (m : ℕ) (N : ℝ) (p : partSpace m N) :
    (youngConjPartSpaceHomeomorph m N p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) =
      youngConj m p.1 := by rfl

@[simp]
lemma youngConjPartSpaceHomeomorph_symm (m : ℕ) (N : ℝ) :
    (youngConjPartSpaceHomeomorph m N).symm = youngConjPartSpaceHomeomorph m N := by rfl

/-- The fixed locus $\mathcal{F} = \{ p \in \mathcal{P}_m(N) : \mathcal{Y}(p) = p \}$. -/
def youngFixed (m : ℕ) (N : ℝ) : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  {p ∈ partSpace m N | youngConj m p = p}

lemma youngFixed_def (m : ℕ) (N : ℝ) :
    youngFixed m N = {p ∈ partSpace m N | youngConj m p = p} := by rfl

@[simp, grind =]
lemma mem_youngFixed_iff_eq {m : ℕ} {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    p ∈ youngFixed m N ↔ p ∈ partSpace m N ∧ youngConj m p = p := by rfl

/-- Characterization of the fixed locus $\mathcal{F}$ of $\mathcal{Y}$ in $\mathcal{P}_m(N)$. -/
theorem mem_youngFixed_iff {m : ℕ} {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    p ∈ youngFixed m N ↔
      p ∈ partSpace m N ∧
        ∀ i : Fin (m + 1),
          p.1 i = ∑ j : Fin (m + 1), if j.val ≤ m - i.val then p.2 j else 0 := by
  refine ⟨fun ⟨hp, hfix⟩ ↦ ⟨hp, fun i ↦ ?_⟩, fun ⟨hp, hsum⟩ ↦ ⟨hp, ?_⟩⟩
  · conv_lhs => rw [← hfix]
    rw [youngConj_fst_apply]
  · have h1 : (youngConj m p).1 = p.1 := funext fun i ↦ by rw [youngConj_fst_apply, hsum i]
    have h2 : (youngConj m p).2 = p.2 := by
      have h0 : p.1 = (youngConj m (0, p.2)).1 := funext fun i ↦ by
        simpa [youngConj_fst_apply] using hsum i
      have hfst : (youngConj m p).2 = (youngConj m (youngConj m (0, p.2))).2 := by
        ext j; refine Fin.cases ?_ (fun r ↦ ?_) j
        · simp only [youngConj_snd_zero, ← h0]
        · simp only [youngConj_snd_succ, ← h0]
      rw [hfst, youngConj_youngConj]
    exact Prod.ext h1 h2

/-- Non-vacuity: the fixed locus `youngFixed m N` is nonempty for every $m \ge 0$ and $N > 0$. -/
theorem nonempty_youngFixed (m : ℕ) {N : ℝ} (hN : 0 < N) : (youngFixed m N).Nonempty := by
  let S : ℝ := ∑ i : Fin (m + 1), ((m + 1 - i.val : ℕ) : ℝ)
  have hS : 0 < S := Finset.sum_pos
    (fun i _ ↦ Nat.cast_pos.mpr (Nat.sub_pos_of_lt i.isLt)) Finset.univ_nonempty
  let c : ℝ := Real.sqrt (N / S)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hN hS)
  let k : Fin (m + 1) → ℝ := fun _ ↦ c
  let lam : Fin (m + 1) → ℝ := fun i ↦ ((m + 1 - i.val : ℕ) : ℝ) * c
  have hfix : ∀ i : Fin (m + 1),
      lam i = ∑ j : Fin (m + 1), if j.val ≤ m - i.val then k j else 0 := fun i ↦ by
    have hcard : (Finset.univ.filter fun j : Fin (m + 1) ↦ j.val ≤ m - i.val).card =
        m + 1 - i.val := by
      rw [← Finset.card_range (m + 1 - i.val)]
      refine Finset.card_nbij (fun j : Fin (m + 1) ↦ j.val) ?_ Fin.val_injective.injOn ?_
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_coe, Finset.mem_range]; omega
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_range] at ha
        exact ⟨⟨a, by omega⟩, by simp; omega, rfl⟩
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
  have htri : lam ∈ triCone m := by
    rw [mem_triCone_iff_succ]
    refine ⟨fun i ↦ ?_, by simp [lam, hc]⟩
    exact mul_lt_mul_of_pos_right
      (by exact_mod_cast (by simp; omega : m + 1 - i.succ.val < m + 1 - i.castSucc.val)) hc
  have hdot : ∑ i : Fin (m + 1), lam i * k i = N := by
    have hmul : ∀ i : Fin (m + 1), lam i * k i = ((m + 1 - i.val : ℕ) : ℝ) * (c * c) :=
      fun i ↦ by dsimp [lam, k]; ring
    simp_rw [hmul, ← Finset.sum_mul]
    change S * (c * c) = N
    rw [Real.mul_self_sqrt (div_pos hN hS).le, mul_div_cancel₀ N hS.ne']
  exact ⟨(lam, k), mem_youngFixed_iff.mpr ⟨mem_partSpace_iff.mpr ⟨htri, fun _ ↦ hc, hdot⟩, hfix⟩⟩

end HomogeneousYoung

section YoungDiagramBridge

/-- The row-length list obtained by concatenating $k_i$ copies of $\lambda_i$ for
$i = 0, \dots, m$. -/
def rowLensOfPair (m : ℕ) (lam k : Fin (m + 1) → ℕ) : List ℕ :=
  (List.ofFn fun i : Fin (m + 1) ↦ List.replicate (k i) (lam i)).flatten

lemma rowLensOfPair_def (m : ℕ) (lam k : Fin (m + 1) → ℕ) :
    rowLensOfPair m lam k =
      (List.ofFn fun i : Fin (m + 1) ↦ List.replicate (k i) (lam i)).flatten := by rfl

/-- When $\lambda$ is weakly decreasing, `rowLensOfPair m lam k` is weakly decreasing. -/
theorem rowLensOfPair_sortedGE {m : ℕ} {lam k : Fin (m + 1) → ℕ} (hlam : Antitone lam) :
    (rowLensOfPair m lam k).SortedGE := by
  rw [rowLensOfPair_def, List.sortedGE_iff_pairwise, List.pairwise_flatten]
  refine ⟨fun l hl ↦ ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact List.pairwise_replicate.mpr (Or.inr le_rfl)
  · rw [List.pairwise_ofFn]
    intro i j hij a ha b hb
    rw [(List.mem_replicate.mp ha).2, (List.mem_replicate.mp hb).2]
    exact hlam hij.le

/-- The `YoungDiagram` associated to a pair $(\lambda, k)$ with $\lambda$ weakly decreasing,
having $k_i$ rows of length $\lambda_i$. -/
def youngDiagramOfPair {m : ℕ} (lam k : Fin (m + 1) → ℕ) (hlam : Antitone lam) :
    YoungDiagram :=
  YoungDiagram.ofRowLens (rowLensOfPair m lam k) (rowLensOfPair_sortedGE hlam)

lemma youngDiagramOfPair_def {m : ℕ} (lam k : Fin (m + 1) → ℕ) (hlam : Antitone lam) :
    youngDiagramOfPair lam k hlam =
      YoungDiagram.ofRowLens (rowLensOfPair m lam k) (rowLensOfPair_sortedGE hlam) := by rfl

/-- Integer Young conjugation on pairs $(\lambda, k) : (\mathrm{Fin}\,(m+1) \to \mathbb{N})^2$. -/
def youngConjNat (m : ℕ) (lam k : Fin (m + 1) → ℕ) :
    (Fin (m + 1) → ℕ) × (Fin (m + 1) → ℕ) :=
  (fun i ↦ ∑ j : Fin (m + 1), if j.val ≤ m - i.val then k j else 0,
   Fin.cases (lam (Fin.last m))
     (fun j : Fin m ↦ lam ⟨m - 1 - j.val, by omega⟩ - lam ⟨m - j.val, by omega⟩))

lemma youngConjNat_def (m : ℕ) (lam k : Fin (m + 1) → ℕ) :
    youngConjNat m lam k =
      (fun i ↦ ∑ j : Fin (m + 1), if j.val ≤ m - i.val then k j else 0,
       Fin.cases (lam (Fin.last m))
         (fun j : Fin m ↦ lam ⟨m - 1 - j.val, by omega⟩ - lam ⟨m - j.val, by omega⟩)) := by rfl

@[simp, grind =]
lemma youngConjNat_fst_apply (m : ℕ) (lam k : Fin (m + 1) → ℕ) (i : Fin (m + 1)) :
    (youngConjNat m lam k).1 i = ∑ j : Fin (m + 1), if j.val ≤ m - i.val then k j else 0 := by rfl

@[simp, grind =]
lemma youngConjNat_snd_zero (m : ℕ) (lam k : Fin (m + 1) → ℕ) :
    (youngConjNat m lam k).2 0 = lam (Fin.last m) := by simp [youngConjNat]

@[simp, grind =]
lemma youngConjNat_snd_succ (m : ℕ) (lam k : Fin (m + 1) → ℕ) (j : Fin m) :
    (youngConjNat m lam k).2 j.succ =
      lam ⟨m - 1 - j.val, by omega⟩ - lam ⟨m - j.val, by omega⟩ := by simp [youngConjNat]

/-- The first component of `youngConjNat m lam k` is always weakly decreasing. -/
theorem youngConjNat_fst_antitone (m : ℕ) (lam k : Fin (m + 1) → ℕ) :
    Antitone (youngConjNat m lam k).1 := by
  intro a b hab
  simp only [youngConjNat_fst_apply]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hb : j.val ≤ m - b.val
  · simp [hb, hb.trans (Nat.sub_le_sub_left hab m)]
  · simp [hb]

/-- When all multiplicities $k_i$ are positive, the conjugate parts `(youngConjNat m lam k).1`
are strictly decreasing and positive. -/
theorem youngConjNat_strictAnti {m : ℕ} {lam k : Fin (m + 1) → ℕ} (hk : ∀ i, 0 < k i) :
    StrictAnti (youngConjNat m lam k).1 ∧ 0 < (youngConjNat m lam k).1 (Fin.last m) := by
  refine ⟨fun a b hab ↦ ?_, ?_⟩
  · simp only [youngConjNat_fst_apply]
    let j₀ : Fin (m + 1) := ⟨m - a.val, by omega⟩
    have hj₀a : j₀.val ≤ m - a.val := by simp [j₀]
    have hj₀b : ¬ j₀.val ≤ m - b.val := by have : a.val < b.val := hab; dsimp [j₀]; omega
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ _, by simp [hj₀a, hj₀b, hk j₀]⟩
    by_cases hb : j.val ≤ m - b.val
    · simp [hb, hb.trans (Nat.sub_le_sub_left hab.le m)]
    · simp [hb]
  · rw [youngConjNat_fst_apply]
    have h0 : 0 < if (0 : Fin (m + 1)).val ≤ m - (Fin.last m).val then k 0 else 0 := by
      simpa using hk 0
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum (f := fun j : Fin (m + 1) ↦
          if j.val ≤ m - (Fin.last m).val then k j else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (m + 1))))

/-- When $\lambda$ is strictly decreasing and positive, all conjugate multiplicities
`(youngConjNat m lam k).2` are positive. -/
theorem youngConjNat_pos {m : ℕ} {lam k : Fin (m + 1) → ℕ} (hlam : StrictAnti lam)
    (hpos : 0 < lam (Fin.last m)) (j : Fin (m + 1)) : 0 < (youngConjNat m lam k).2 j := by
  refine Fin.cases (by rw [youngConjNat_snd_zero]; exact hpos) (fun r ↦ ?_) j
  rw [youngConjNat_snd_succ, Nat.sub_pos_iff_lt]
  exact hlam (Fin.lt_def.mpr (by dsimp; omega))

/-- Integer Young conjugation casts compatibly to real homogeneous Young conjugation when
$\lambda$ is weakly decreasing. -/
theorem youngConj_natCast {m : ℕ} {lam k : Fin (m + 1) → ℕ} (hlam : Antitone lam) :
    youngConj m (fun i ↦ (lam i : ℝ), fun i ↦ (k i : ℝ)) =
      (fun i ↦ ((youngConjNat m lam k).1 i : ℝ),
       fun i ↦ ((youngConjNat m lam k).2 i : ℝ)) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp [youngConj_fst_apply, youngConjNat_fst_apply, apply_ite Nat.cast]
  · refine Fin.cases (by simp) (fun r ↦ ?_) i
    simp only [youngConj_snd_succ, youngConjNat_snd_succ]
    rw [Nat.cast_sub (hlam (Fin.le_def.mpr (by dsimp; omega)))]

private lemma sum_ofRowLens_cells (w : List ℕ) (hw : w.SortedGE) :
    (YoungDiagram.ofRowLens w hw).card = w.sum := by
  have hf : ∀ c ∈ (YoungDiagram.ofRowLens w hw).cells, c.1 ∈ Finset.range w.length := by
    intro c hc
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens] at hc
    exact Finset.mem_range.mpr hc.1
  have hr : ∀ i ∈ Finset.range w.length,
      ({c ∈ (YoungDiagram.ofRowLens w hw).cells | c.1 = i}).card = w[i]?.getD 0 := by
    intro i hi
    have hi' : i < w.length := Finset.mem_range.mp hi
    change ((YoungDiagram.ofRowLens w hw).row i).card = w[i]?.getD 0
    rw [← YoungDiagram.rowLen_eq_card, YoungDiagram.rowLen_ofRowLens ⟨i, hi'⟩]
    simp [hi']
  rw [YoungDiagram.card, Finset.card_eq_sum_card_fiberwise hf, Finset.sum_congr rfl hr]
  clear hf hr hw
  induction w with
  | nil => simp
  | cons a t ih =>
      rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm a t.sum]
      simp [ih]

/-- The number of boxes of `youngDiagramOfPair lam k hlam` equals $\sum_{i=0}^m \lambda_i k_i$. -/
theorem card_youngDiagramOfPair {m : ℕ} (lam k : Fin (m + 1) → ℕ) (hlam : Antitone lam) :
    (youngDiagramOfPair lam k hlam).card = ∑ i : Fin (m + 1), lam i * k i := by
  rw [youngDiagramOfPair_def, sum_ofRowLens_cells, rowLensOfPair_def, List.sum_flatten,
    List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [List.sum_replicate, smul_eq_mul, mul_comm]

private lemma mem_flatten_ofFn_replicate_iff :
    ∀ {n : ℕ} {a b : Fin n → ℕ}, Antitone a →
      ∀ i j : ℕ,
        (∃ hi : i < ((List.ofFn fun t : Fin n ↦ List.replicate (b t) (a t)).flatten).length,
          j < ((List.ofFn fun t : Fin n ↦ List.replicate (b t) (a t)).flatten)[i]'hi) ↔
        ∃ s : Fin n, i < (∑ t : Fin n, if t ≤ s then b t else 0) ∧ j < a s
  | 0, _, _, _, _, _ => by simp
  | n + 1, a, b, ha, i, j => by
      have ha' : Antitone (fun t : Fin n ↦ a t.succ) :=
        fun _ _ h ↦ ha (Fin.succ_le_succ_iff.mpr h)
      have ih := mem_flatten_ofFn_replicate_iff (b := fun t ↦ b t.succ) ha' (i - b 0) j
      rw [List.ofFn_succ, List.flatten_cons]
      by_cases hi0 : i < b 0
      · have hlen : i < (List.replicate (b 0) (a 0) ++
            (List.ofFn fun t : Fin n ↦ List.replicate (b t.succ) (a t.succ)).flatten).length := by
          rw [List.length_append, List.length_replicate]; omega
        have hget : (List.replicate (b 0) (a 0) ++
            (List.ofFn fun t : Fin n ↦ List.replicate (b t.succ) (a t.succ)).flatten)[i]'hlen =
            a 0 := by
          rw [List.getElem_append_left (by simp [hi0]), List.getElem_replicate]
        refine ⟨fun ⟨_, hj⟩ ↦ ⟨0, by simpa using hi0, hget ▸ hj⟩,
          fun ⟨s, _, hj⟩ ↦ ⟨hlen, by rw [hget]; exact lt_of_lt_of_le hj (ha (Fin.zero_le s))⟩⟩
      · have hi0' : b 0 ≤ i := Nat.le_of_not_lt hi0
        refine ⟨fun ⟨happend, hj⟩ ↦ ?_, fun ⟨s, hsum, hj⟩ ↦ ?_⟩
        · have htail : i - b 0 <
              (List.ofFn fun t : Fin n ↦ List.replicate (b t.succ) (a t.succ)).flatten.length := by
            rw [List.length_append, List.length_replicate] at happend; omega
          have hget : (List.replicate (b 0) (a 0) ++
              (List.ofFn fun t : Fin n ↦ List.replicate (b t.succ) (a t.succ)).flatten)[i] =
              (List.ofFn fun t : Fin n ↦
                List.replicate (b t.succ) (a t.succ)).flatten[i - b 0]'htail := by
            rw [List.getElem_append_right (by simp [hi0'])]
            simp only [List.length_replicate]
          obtain ⟨s', hs', hjs'⟩ := ih.mp ⟨htail, hget ▸ hj⟩
          refine ⟨s'.succ, ?_, hjs'⟩
          rw [Fin.sum_univ_succ]; simp only [Fin.zero_le, ite_true, Fin.succ_le_succ_iff]; omega
        · refine s.cases (fun hs _ ↦ ?_) (fun s' hs hj' ↦ ?_) hsum hj
          · simp only [Fin.le_zero_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hs
            exact (hi0 hs).elim
          · rw [Fin.sum_univ_succ] at hs
            simp only [Fin.zero_le, ite_true, Fin.succ_le_succ_iff] at hs
            obtain ⟨htail, hget'⟩ := ih.mpr ⟨s', by omega, hj'⟩
            have happend : i < (List.replicate (b 0) (a 0) ++
                (List.ofFn fun t : Fin n ↦
                  List.replicate (b t.succ) (a t.succ)).flatten).length := by
              rw [List.length_append, List.length_replicate]; omega
            refine ⟨happend, ?_⟩
            rw [List.getElem_append_right (by simp [hi0'])]
            simpa only [List.length_replicate] using hget'

/-- Cell membership characterization for `youngDiagramOfPair lam k hlam`. -/
theorem mem_youngDiagramOfPair_iff {m : ℕ} {lam k : Fin (m + 1) → ℕ} (hlam : Antitone lam)
    {i j : ℕ} :
    (i, j) ∈ youngDiagramOfPair lam k hlam ↔
      ∃ s : Fin (m + 1), i < (∑ t : Fin (m + 1), if t ≤ s then k t else 0) ∧ j < lam s := by
  rw [youngDiagramOfPair_def, YoungDiagram.mem_ofRowLens]
  exact mem_flatten_ofFn_replicate_iff hlam i j

private lemma sum_le_youngConjNat_snd {m : ℕ} {lam : Fin (m + 1) → ℕ} (hlam : Antitone lam)
    (k : Fin (m + 1) → ℕ) (r : Fin (m + 1)) :
    ∑ t : Fin (m + 1), (if t ≤ r then (youngConjNat m lam k).2 t else 0) = lam (Fin.rev r) := by
  have haux : ∀ d : ℕ, d ≤ m →
      lam (Fin.last m) + ∑ s : Fin m, (if s.val < d then (youngConjNat m lam k).2 s.succ else 0) =
        lam ⟨m - d, by omega⟩ := by
    intro d hd
    induction d with
    | zero => simp; rfl
    | succ d ih =>
        let s₀ : Fin m := ⟨d, hd⟩
        have hstep :
            ∑ s : Fin m, (if s.val < d + 1 then (youngConjNat m lam k).2 s.succ else 0) =
              (∑ s : Fin m, if s.val < d then (youngConjNat m lam k).2 s.succ else 0) +
                (lam ⟨m - 1 - d, by omega⟩ - lam ⟨m - d, by omega⟩) := by
          have hsplit : ∀ s : Fin m,
              (if s.val < d + 1 then (youngConjNat m lam k).2 s.succ else 0) =
                (if s.val < d then (youngConjNat m lam k).2 s.succ else 0) +
                  if s = s₀ then (youngConjNat m lam k).2 s₀.succ else 0 := fun s ↦ by
            by_cases hs : s = s₀
            · subst hs; simp [s₀]
            · have hv : s.val ≠ d := fun heq ↦ hs (Fin.ext (by simpa [s₀] using heq))
              simp [hs, show s.val < d + 1 ↔ s.val < d by omega]
          simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
            youngConjNat_snd_succ]; rfl
        have hle : lam ⟨m - d, by omega⟩ ≤ lam ⟨m - 1 - d, by omega⟩ :=
          hlam (Fin.le_def.mpr (by dsimp; omega))
        rw [hstep, ← add_assoc, ih (Nat.le_of_succ_le hd), Nat.add_sub_cancel' hle]
        congr 1; exact Fin.ext (by dsimp; omega)
  rw [Fin.sum_univ_succ]
  simp only [Fin.zero_le, ite_true, youngConjNat_snd_zero]
  have hlt : ∑ s : Fin m, (if s.succ ≤ r then (youngConjNat m lam k).2 s.succ else 0) =
      ∑ s : Fin m, (if s.val < r.val then (youngConjNat m lam k).2 s.succ else 0) :=
    Finset.sum_congr rfl fun s _ ↦ by simp [Fin.le_def]
  rw [hlt, haux r.val (Nat.le_of_lt_succ r.isLt)]
  congr 1; exact Fin.ext (by simp [Fin.val_rev])

/-- Integer Young conjugation is an involution when $\lambda$ is weakly decreasing. -/
theorem youngConjNat_youngConjNat {m : ℕ} {lam k : Fin (m + 1) → ℕ} (hlam : Antitone lam) :
    youngConjNat m (youngConjNat m lam k).1 (youngConjNat m lam k).2 = (lam, k) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · rw [youngConjNat_fst_apply]
    simp_rw [show ∀ j : Fin (m + 1), j.val ≤ m - i.val ↔ j ≤ Fin.rev i from
      fun j ↦ by simp only [Fin.le_def, Fin.val_rev]; omega]
    rw [sum_le_youngConjNat_snd hlam k (Fin.rev i), Fin.rev_rev]
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [youngConjNat_snd_zero, youngConjNat_fst_apply]
      exact (Finset.sum_eq_single 0 (fun r _ hr ↦ by simp [hr])
        (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by simp)
    · rw [youngConjNat_snd_succ, youngConjNat_fst_apply, youngConjNat_fst_apply]
      have hsplit :
          ∑ r : Fin (m + 1), (if r.val ≤ m - (m - 1 - j.val) then k r else 0) =
            (∑ r : Fin (m + 1), if r.val ≤ m - (m - j.val) then k r else 0) + k j.succ := by
        rw [show m - (m - 1 - j.val) = j.val + 1 by omega, show m - (m - j.val) = j.val by omega]
        have hpt : ∀ r : Fin (m + 1),
            (if r.val ≤ j.val + 1 then k r else 0) =
              (if r.val ≤ j.val then k r else 0) + if r = j.succ then k r else 0 := fun r ↦ by
          by_cases hr : r = j.succ
          · subst hr; simp
          · have hv : r.val ≠ j.val + 1 := fun heq ↦ hr (Fin.ext (by simp [heq]))
            simp [hr, show r.val ≤ j.val + 1 ↔ r.val ≤ j.val by omega]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsplit, Nat.add_sub_cancel_left]

/-- Integer Young conjugation preserves $\sum_{i=0}^m \lambda_i k_i$ when $\lambda$ is weakly
decreasing. -/
theorem sum_mul_youngConjNat {m : ℕ} {lam k : Fin (m + 1) → ℕ} (hlam : Antitone lam) :
    ∑ i : Fin (m + 1), (youngConjNat m lam k).1 i * (youngConjNat m lam k).2 i =
      ∑ i : Fin (m + 1), lam i * k i := by
  have hcast :
      ((∑ i : Fin (m + 1), (youngConjNat m lam k).1 i * (youngConjNat m lam k).2 i : ℕ) : ℝ) =
        ((∑ i : Fin (m + 1), lam i * k i : ℕ) : ℝ) := by
    push_cast
    have hsum := sum_mul_youngConj m (fun i ↦ (lam i : ℝ), fun i ↦ (k i : ℝ))
    rw [youngConj_natCast hlam] at hsum
    exact hsum
  exact Nat.cast_injective hcast

private lemma youngDiagramOfPair_congr {m : ℕ} {lam₁ lam₂ k₁ k₂ : Fin (m + 1) → ℕ}
    {h₁ : Antitone lam₁} {h₂ : Antitone lam₂} (hl : lam₁ = lam₂) (hk : k₁ = k₂) :
    youngDiagramOfPair lam₁ k₁ h₁ = youngDiagramOfPair lam₂ k₂ h₂ := by
  subst hl; subst hk; rfl

/-- Transposing the Young diagram of $(\lambda, k)$ yields the Young diagram of its integer
Young conjugate `youngConjNat m lam k`. -/
theorem transpose_youngDiagramOfPair {m : ℕ} (lam k : Fin (m + 1) → ℕ) (hlam : Antitone lam) :
    (youngDiagramOfPair lam k hlam).transpose =
      youngDiagramOfPair (youngConjNat m lam k).1 (youngConjNat m lam k).2
        (youngConjNat_fst_antitone m lam k) := by
  ext ⟨r, c⟩
  change (r, c) ∈ (youngDiagramOfPair lam k hlam).transpose ↔
    (r, c) ∈ youngDiagramOfPair (youngConjNat m lam k).1 (youngConjNat m lam k).2 _
  rw [YoungDiagram.mem_transpose, Prod.swap_prod_mk, mem_youngDiagramOfPair_iff hlam,
    mem_youngDiagramOfPair_iff (youngConjNat_fst_antitone m lam k)]
  have hsum_k : ∀ s : Fin (m + 1),
      (∑ t : Fin (m + 1), if t ≤ s then k t else 0) = (youngConjNat m lam k).1 (Fin.rev s) := by
    intro s
    rw [youngConjNat_fst_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have heqv : t ≤ s ↔ t.val ≤ m - (Fin.rev s).val := by
      simp only [Fin.le_def, Fin.val_rev]; omega
    simp only [heqv]
  refine ⟨fun ⟨s, hc, hr⟩ ↦ ⟨Fin.rev s, ?_, ?_⟩, fun ⟨t, hr, hc⟩ ↦ ⟨Fin.rev t, ?_, ?_⟩⟩
  · rw [sum_le_youngConjNat_snd hlam k (Fin.rev s), Fin.rev_rev]; exact hr
  · rwa [← hsum_k s]
  · rw [hsum_k (Fin.rev t), Fin.rev_rev]; exact hc
  · rw [sum_le_youngConjNat_snd hlam k t] at hr; exact hr

/-- When $\lambda$ is weakly decreasing with positive last entry, reading `rowLens` off
`youngDiagramOfPair lam k hlam` recovers `rowLensOfPair m lam k`. -/
theorem rowLens_youngDiagramOfPair {m : ℕ} (lam k : Fin (m + 1) → ℕ) (hlam : Antitone lam)
    (hpos : 0 < lam (Fin.last m)) :
    (youngDiagramOfPair lam k hlam).rowLens = rowLensOfPair m lam k := by
  rw [youngDiagramOfPair_def]
  refine YoungDiagram.rowLens_ofRowLens_eq_self fun x hx ↦ ?_
  rw [rowLensOfPair_def, List.mem_flatten] at hx
  obtain ⟨l, hl, hxl⟩ := hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  rw [(List.mem_replicate.mp hxl).2]
  exact lt_of_lt_of_le hpos (hlam (Fin.le_last i))

/-- Integer partition pairs with $\lambda$ strictly decreasing and $\lambda_m, k_i > 0$ embed
into $\mathcal{P}_m(\sum \lambda_i k_i)$, compatibly with `youngConj`. -/
theorem natCast_mem_partSpace {m : ℕ} {lam k : Fin (m + 1) → ℕ} (hlam : StrictAnti lam)
    (hpos : 0 < lam (Fin.last m)) (hk : ∀ i, 0 < k i) :
    (fun i ↦ (lam i : ℝ), fun i ↦ (k i : ℝ)) ∈
        partSpace m ((∑ i : Fin (m + 1), lam i * k i : ℕ) : ℝ) ∧
      youngConj m (fun i ↦ (lam i : ℝ), fun i ↦ (k i : ℝ)) ∈
        partSpace m ((∑ i : Fin (m + 1), lam i * k i : ℕ) : ℝ) := by
  have hp : (fun i ↦ (lam i : ℝ), fun i ↦ (k i : ℝ)) ∈
      partSpace m ((∑ i : Fin (m + 1), lam i * k i : ℕ) : ℝ) := by
    rw [mem_partSpace_iff, mem_triCone_iff]
    refine ⟨⟨fun a b hab ↦ Nat.cast_lt.mpr (hlam hab), Nat.cast_pos.mpr hpos⟩,
      fun i ↦ Nat.cast_pos.mpr (hk i), ?_⟩
    push_cast; rfl
  exact ⟨hp, youngConj_mem_partSpace hp⟩

/-- An integer pair embeds into $\mathcal{P}_m(N)$ if and only if it is a strict integer
partition of $N$. -/
theorem natCast_mem_partSpace_iff {m N : ℕ} (lam k : Fin (m + 1) → ℕ) :
    (fun i ↦ (lam i : ℝ), fun i ↦ (k i : ℝ)) ∈ partSpace m (N : ℝ) ↔
      StrictAnti lam ∧ 0 < lam (Fin.last m) ∧ (∀ i, 0 < k i) ∧ ∑ i, lam i * k i = N := by
  refine ⟨fun hp ↦ ?_, fun ⟨hlam, hpos, hk, hsum⟩ ↦ hsum ▸ (natCast_mem_partSpace hlam hpos hk).1⟩
  rw [mem_partSpace_iff, mem_triCone_iff] at hp
  refine ⟨fun a b hab ↦ Nat.cast_lt.mp (hp.1.1 hab), Nat.cast_pos.mp hp.1.2,
    fun i ↦ Nat.cast_pos.mp (hp.2.1 i), Nat.cast_injective (R := ℝ) ?_⟩
  rw [Nat.cast_sum]
  simp_rw [Nat.cast_mul]
  exact hp.2.2

/-- Strict integer-partition conjugation equivalence:
$\mathcal{Y}(\lambda, k) \vdash N \iff (\lambda, k) \vdash N$. -/
theorem youngConjNat_partition_iff {m N : ℕ} (lam k : Fin (m + 1) → ℕ) :
    (StrictAnti (youngConjNat m lam k).1 ∧ 0 < (youngConjNat m lam k).1 (Fin.last m) ∧
      (∀ i, 0 < (youngConjNat m lam k).2 i) ∧
      ∑ i, (youngConjNat m lam k).1 i * (youngConjNat m lam k).2 i = N) ↔
      (StrictAnti lam ∧ 0 < lam (Fin.last m) ∧ (∀ i, 0 < k i) ∧ ∑ i, lam i * k i = N) := by
  have hstrict : ∀ f : Fin (m + 1) → ℕ,
      (∀ i : Fin m, f i.succ < f i.castSucc) → StrictAnti f := by
    intro f hf a b hab
    induction b using Fin.induction with
    | zero => exact (Fin.not_lt_zero a hab).elim
    | succ j ih =>
        rcases eq_or_lt_of_le (Fin.le_castSucc_iff.mpr hab) with rfl | hlt
        · exact hf j
        · exact (hf j).trans (ih hlt)
  constructor
  · rintro ⟨h_anti', h_pos', hk', h_sum'⟩
    have h_anti : StrictAnti lam := by
      refine hstrict lam fun i ↦ ?_
      let j : Fin m := ⟨m - 1 - i.val, by omega⟩
      have hj := hk' j.succ
      rw [youngConjNat_snd_succ, Nat.sub_pos_iff_lt] at hj
      have h1 : (⟨m - j.val, by omega⟩ : Fin (m + 1)) = i.succ := Fin.ext (by dsimp [j]; omega)
      have h2 : (⟨m - 1 - j.val, by omega⟩ : Fin (m + 1)) = i.castSucc :=
        Fin.ext (by dsimp [j]; omega)
      rwa [h1, h2] at hj
    have h_pos : 0 < lam (Fin.last m) := by simpa using hk' 0
    have hinv := youngConjNat_youngConjNat (k := k) h_anti.antitone
    have hk : ∀ i, 0 < k i := fun i ↦ by
      have hi := youngConjNat_pos (k := (youngConjNat m lam k).2) h_anti' h_pos' i
      simpa [hinv] using hi
    exact ⟨h_anti, h_pos, hk, (sum_mul_youngConjNat h_anti.antitone).symm.trans h_sum'⟩
  · rintro ⟨h_anti, h_pos, hk, h_sum⟩
    exact ⟨(youngConjNat_strictAnti hk).1, (youngConjNat_strictAnti hk).2,
      youngConjNat_pos h_anti h_pos, (sum_mul_youngConjNat h_anti.antitone).trans h_sum⟩

/-- Symmetry of integer Young conjugation equations when both parts are weakly decreasing. -/
theorem youngConjNat_eq_iff {m : ℕ} {lam k lam' k' : Fin (m + 1) → ℕ}
    (hlam : Antitone lam) (hlam' : Antitone lam') :
    youngConjNat m lam k = (lam', k') ↔ youngConjNat m lam' k' = (lam, k) :=
  ⟨fun h ↦ by have hi := youngConjNat_youngConjNat (k := k) hlam; rwa [h] at hi,
   fun h ↦ by have hi := youngConjNat_youngConjNat (k := k') hlam'; rwa [h] at hi⟩

/-- Concrete partition conjugation witness: $(5, 3, 1) \times [2, 4, 5] \mapsto
(11, 6, 2) \times [1, 2, 2]$ of $27$. -/
theorem youngDiagramOfPair_example_27 :
    let lam : Fin 3 → ℕ := ![5, 3, 1]
    let k : Fin 3 → ℕ := ![2, 4, 5]
    let hlam : Antitone lam := Fin.antitone_iff_succ_le.mpr (by decide)
    let hconj : Antitone ![11, 6, 2] := Fin.antitone_iff_succ_le.mpr (by decide)
    (youngDiagramOfPair lam k hlam).card = 27 ∧
      youngConjNat 2 lam k = (![11, 6, 2], ![1, 2, 2]) ∧
      (youngDiagramOfPair lam k hlam).transpose =
        youngDiagramOfPair ![11, 6, 2] ![1, 2, 2] hconj := by
  intro lam k hlam hconj
  have hc : (youngDiagramOfPair lam k hlam).card = 27 := by
    rw [card_youngDiagramOfPair, Fin.sum_univ_three]; norm_num [lam, k]
  have hy : youngConjNat 2 lam k = (![11, 6, 2], ![1, 2, 2]) := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · fin_cases i <;> simp [youngConjNat_fst_apply, Fin.sum_univ_three, lam, k]
    · fin_cases i <;> decide
  refine ⟨hc, hy, ?_⟩
  rw [transpose_youngDiagramOfPair lam k hlam]
  exact youngDiagramOfPair_congr (congrArg Prod.fst hy) (congrArg Prod.snd hy)

end YoungDiagramBridge

/-- Counterexample to the historical $\lambda_m$ draft typo in the fixed-locus characterization
(persisting in the commented-out block at lines 288–289 of `Garrity-Fox_Tree_Structure.tex`,
corrected in `v2` at lines 1271–1272): $(4, 2, 1) \times [1, 1, 2]$ lies in $\mathcal{F} \subset
\mathcal{P}_2(8)$, yet $\lambda_0 = 4 \ne 3 = k_0 + k_1 + \lambda_2$. -/
theorem youngFixed_sourceFormula_counterexample :
    let p : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (![4, 2, 1], ![1, 1, 2])
    p ∈ youngFixed 2 8 ∧ p.1 0 ≠ p.2 0 + p.2 1 + p.1 (Fin.last 2) := by
  intro p
  have hp : p ∈ partSpace 2 8 := by
    rw [mem_partSpace_iff, mem_triCone_iff_succ]
    refine ⟨⟨fun i ↦ ?_, by norm_num [p]⟩, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [p]
    · fin_cases i <;> norm_num [p]
    · simp [p, Fin.sum_univ_three]; norm_num
  have hfix : ∀ i : Fin 3,
      p.1 i = ∑ j : Fin 3, if j.val ≤ 2 - i.val then p.2 j else 0 := fun i ↦ by
    fin_cases i <;> simp [p, Fin.sum_univ_three] <;> norm_num
  exact ⟨mem_youngFixed_iff.mpr ⟨hp, hfix⟩, by norm_num [p]⟩

attribute [nolint defsWithUnderscore]
  youngConj youngConjLinearEquiv youngConjContinuousLinearEquiv youngConjPartSpaceEquiv
  youngConjPartSpaceHomeomorph youngFixed rowLensOfPair youngDiagramOfPair youngConjNat

end Papers.arxiv_2606_28014
