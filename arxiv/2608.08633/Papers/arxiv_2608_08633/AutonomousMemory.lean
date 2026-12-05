module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonis Polemitis, Nicholas Christakis,
   Dimitris Drikakis, "Exact Finite-Horizon Memory, Conditioning, and Dissipative Decay in
   Coarse Upwind Finite-Volume Prediction", arXiv:2608.08633, https://arxiv.org/abs/2608.08633.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08633.EncoderAndRank
import Mathlib.Tactic

/-!
# Invisible Subspace, Periodic Gauge, and Minimal Autonomous Predictive State

Formalization of Corollaries 1–5 in Section 4 (`\label{cor:invisible-subspace}` through
`\label{cor:minimal-autonomous-dimension}`, lines 992–1222) of Polemitis, Christakis, and
Drikakis (`arXiv:2608.08633`), under standard Lean axioms inside
`namespace Papers.arxiv_2608_08633`.

## Main declarations

- `invisibleSubspace`, `mem_invisibleSubspace_iff`, `finrank_invisibleSubspace`,
  `ker_obsMap_eq_invisibleSubspace`: all-horizon invisible subspace $\mathcal{N}_\infty$ and
  its dimension $r - 1$.
- `sharp_finite_delay_separation`, `saturated_history_uniqueness`: sharp finite delay separation
  through $r - 2$ and uniqueness from history through $r - 1$.
- `ker_periodicDiff_eq_span_constOne`, `finrank_ker_periodicDiff`, `periodicDiff_add_const`,
  `parentAvg_upwindOp_succ_gauge_invariant`, `rawLocalQueue_inv_eq_rightCollar`,
  `queueAnchorMap`, `saturated_collar_recovery_and_gauge`: saturated collar recovery and periodic
  flux gauge reduction.
- `satState`, `satStateOutput`, `autonomous_satState_update`: autonomous saturated predictive
  state $Z_n$ and fixed linear update map $\mathcal{F}$.
- `minimal_autonomous_dimension`, `autonomous_satState_attains_minimal_dimension`: minimal
  autonomous predictive-state dimension $Pr - r + 1$ and exact attainment.

## Source correspondence

- `sn-article.tex`, lines 992–1222.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_08633

open scoped Matrix RealInnerProductSpace

section InvisibleSubspace

/-- All-horizon invisible subspace $\mathcal{N}_\infty \subset \mathbb{R}^{Pr}$, consisting of
fine-grid states repeating a single zero-sum child profile $c \in \mathbb{R}^r$ across every
parent cell. -/
noncomputable def invisibleSubspace (P r : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (P * r))) where
  carrier :=
    {x | ∃ c : Fin r → ℝ,
      (∀ K : Fin P, ∀ j : Fin r, x.ofLp (finProdFinEquiv (K, j)) = c j) ∧
        ∑ j : Fin r, c j = 0}
  zero_mem' := ⟨0, fun _ _ ↦ rfl, Finset.sum_const_zero⟩
  add_mem' := by
    rintro x y ⟨cx, hcx, hsumx⟩ ⟨cy, hcy, hsumy⟩
    refine ⟨cx + cy, fun K j ↦ ?_, ?_⟩
    · rw [PiLp.add_apply, Pi.add_apply, hcx K j, hcy K j]
    · simp_rw [Pi.add_apply, Finset.sum_add_distrib, hsumx, hsumy, add_zero]
  smul_mem' := by
    rintro a x ⟨cx, hcx, hsumx⟩
    refine ⟨a • cx, fun K j ↦ ?_, ?_⟩
    · rw [PiLp.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, hcx K j]
    · simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsumx, mul_zero]

/-- Definitional carrier characterization of `invisibleSubspace`. -/
theorem invisibleSubspace_def (P r : ℕ) :
    (invisibleSubspace P r : Set (EuclideanSpace ℝ (Fin (P * r)))) =
      {x | ∃ c : Fin r → ℝ,
        (∀ K : Fin P, ∀ j : Fin r, x.ofLp (finProdFinEquiv (K, j)) = c j) ∧
          ∑ j : Fin r, c j = 0} := by rfl

/-- Membership in `invisibleSubspace P r` holds iff `x` repeats a zero-sum child profile across
all parent cells. -/
@[simp]
theorem mem_invisibleSubspace_iff (P r : ℕ) (x : EuclideanSpace ℝ (Fin (P * r))) :
    x ∈ invisibleSubspace P r ↔
      ∃ c : Fin r → ℝ,
        (∀ K : Fin P, ∀ j : Fin r, x.ofLp (finProdFinEquiv (K, j)) = c j) ∧
          ∑ j : Fin r, c j = 0 := by rfl

private lemma fin_sub_one_eq_ite {r : ℕ} [NeZero r] (j : Fin r) :
    j - 1 =
      if h : 0 < (j : ℕ) then
        ⟨j.1 - 1, by omega⟩
      else
        ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩ := by
  by_cases hj : 0 < (j : ℕ)
  · simp only [hj, ↓reduceDIte]
    apply Fin.ext
    exact Fin.val_sub_one_of_ne_zero (Fin.ne_of_val_ne (Nat.ne_of_gt hj))
  · simp only [hj, ↓reduceDIte]
    have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_not_pos hj)
    subst hj0
    apply Fin.ext
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos r)) with hr1 | hr_gt
    · have h1 : r = 1 := hr1.symm
      subst h1
      simp
    · rw [zero_sub, Fin.val_neg', Fin.val_one' (n := r), Nat.mod_eq_of_lt hr_gt]
      exact Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos r) Nat.one_pos)

private lemma fineShift_mem_invisibleSubspace (P r : ℕ) [NeZero P] [NeZero r]
    {x : EuclideanSpace ℝ (Fin (P * r))} (hx : x ∈ invisibleSubspace P r) :
    fineShift (P * r) x ∈ invisibleSubspace P r := by
  obtain ⟨c, hc, hsum⟩ := (mem_invisibleSubspace_iff P r x).mp hx
  refine (mem_invisibleSubspace_iff P r _).mpr ⟨fun j ↦ c (j - 1), fun K j ↦ ?_, ?_⟩
  · rw [fineShift_finProdFinEquiv]
    by_cases hj : 0 < (j : ℕ)
    · simp only [hj, ↓reduceIte, hc K]
      rw [fin_sub_one_eq_ite j]
      simp only [hj, ↓reduceDIte]
    · simp only [hj, ↓reduceIte, hc (K - 1)]
      rw [fin_sub_one_eq_ite j]
      simp only [hj, ↓reduceDIte]
  · have hsum_eq : ∑ j : Fin r, c (j - 1) = ∑ j : Fin r, c j :=
      Fintype.sum_equiv (Equiv.subRight (1 : Fin r)) _ _ fun _ ↦ rfl
    rw [hsum_eq, hsum]

private lemma upwindOp_mem_invisibleSubspace (P r : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    {x : EuclideanSpace ℝ (Fin (P * r))} (hx : x ∈ invisibleSubspace P r) :
    upwindOp (P * r) lam x ∈ invisibleSubspace P r := by
  have heq : upwindOp (P * r) lam x = (1 - lam) • x + lam • fineShift (P * r) x := by
    ext i
    rw [upwindOp_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, fineShift_apply]
  rw [heq]
  exact (invisibleSubspace P r).add_mem
    ((invisibleSubspace P r).smul_mem (1 - lam) hx)
    ((invisibleSubspace P r).smul_mem lam (fineShift_mem_invisibleSubspace P r hx))

private lemma upwindOp_pow_mem_invisibleSubspace (P r : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (t : ℕ) {x : EuclideanSpace ℝ (Fin (P * r))} (hx : x ∈ invisibleSubspace P r) :
    (upwindOp (P * r) lam ^ t) x ∈ invisibleSubspace P r := by
  induction t with
  | zero => simpa [pow_zero] using hx
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact upwindOp_mem_invisibleSubspace P r lam ih

private lemma parentAvg_eq_zero_of_mem_invisibleSubspace (P r : ℕ)
    {x : EuclideanSpace ℝ (Fin (P * r))} (hx : x ∈ invisibleSubspace P r) :
    parentAvg P r x = 0 := by
  obtain ⟨c, hc, hsum⟩ := (mem_invisibleSubspace_iff P r x).mp hx
  ext K
  rw [parentAvg_apply, PiLp.zero_apply]
  have hK : ∑ j : Fin r, x.ofLp (finProdFinEquiv (K, j)) = ∑ j : Fin r, c j :=
    Finset.sum_congr rfl fun j _ ↦ hc K j
  rw [hK, hsum, mul_zero]

/-- Every vector in `invisibleSubspace P r` lies in `LinearMap.ker (obsMap P r L lam)` for all
horizons `L` and Courant numbers `lam`. -/
theorem invisibleSubspace_le_ker_obsMap (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ) :
    invisibleSubspace P r ≤ LinearMap.ker (obsMap P r L lam) := by
  intro x hx
  rw [LinearMap.mem_ker]
  ext row
  rcases finProdFinEquiv.surjective row with ⟨⟨t, K⟩, rfl⟩
  rw [obsMap_apply, parentAvg_eq_zero_of_mem_invisibleSubspace P r
    (upwindOp_pow_mem_invisibleSubspace P r lam t.1 hx), PiLp.zero_apply, PiLp.zero_apply]

/-- Dimension of the all-horizon invisible subspace:
$\dim \mathcal{N}_\infty = r - 1$. -/
theorem finrank_invisibleSubspace (P r : ℕ) [NeZero P] [NeZero r] :
    Module.finrank ℝ (invisibleSubspace P r) = r - 1 := by
  let sumFun : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ :=
    { toFun := fun c ↦ ∑ j : Fin r, c.ofLp j
      map_add' := fun c₁ c₂ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by simp [Finset.mul_sum] }
  let e : invisibleSubspace P r ≃ₗ[ℝ] LinearMap.ker sumFun :=
    { toFun := fun x ↦
        ⟨WithLp.toLp 2 fun j : Fin r ↦ x.1.ofLp (finProdFinEquiv (0, j)), by
          obtain ⟨c, hc, hsum⟩ := (mem_invisibleSubspace_iff P r x.1).mp x.2
          rw [LinearMap.mem_ker]
          change ∑ j : Fin r, x.1.ofLp (finProdFinEquiv (0, j)) = 0
          simp_rw [hc 0, hsum]⟩
      map_add' := fun x₁ x₂ ↦ by ext j; simp
      map_smul' := fun a x ↦ by ext j; simp
      invFun := fun c ↦
        ⟨WithLp.toLp 2 fun idx ↦ c.1.ofLp (finProdFinEquiv.symm idx).2, by
          refine (mem_invisibleSubspace_iff P r _).mpr ⟨fun j ↦ c.1.ofLp j, fun K j ↦ ?_, ?_⟩
          · dsimp
            rw [Equiv.symm_apply_apply]
          · exact (LinearMap.mem_ker.mp c.2)⟩
      left_inv := fun x ↦ by
        obtain ⟨c, hc, _⟩ := (mem_invisibleSubspace_iff P r x.1).mp x.2
        ext idx
        rcases finProdFinEquiv.surjective idx with ⟨⟨K, j⟩, rfl⟩
        change x.1.ofLp (finProdFinEquiv (0, (finProdFinEquiv.symm (finProdFinEquiv (K, j))).2)) =
          x.1.ofLp (finProdFinEquiv (K, j))
        rw [Equiv.symm_apply_apply, hc 0 j, hc K j]
      right_inv := fun c ↦ by
        ext j
        change c.1.ofLp (finProdFinEquiv.symm (finProdFinEquiv (0, j))).2 = c.1.ofLp j
        rw [Equiv.symm_apply_apply] }
  have hsurj : Function.Surjective sumFun := by
    intro a
    refine ⟨WithLp.toLp 2 fun j : Fin r ↦ if j = 0 then a else 0, ?_⟩
    change ∑ j : Fin r, (if j = 0 then a else 0) = a
    rw [Finset.sum_eq_single (0 : Fin r)]
    · simp
    · intro j _ hj; simp [hj]
    · intro hm; exact absurd (Finset.mem_univ (0 : Fin r)) hm
  have hrange : LinearMap.range sumFun = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hker := sumFun.finrank_range_add_finrank_ker
  rw [hrange, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hker
  rw [e.finrank_eq]
  omega

/-- Saturated observation nullspace:
for `L ≥ r - 1` (`P ≥ 2`, `r ≥ 2`, `lam > 0`), `LinearMap.ker (obsMap P r L lam)` equals
`invisibleSubspace P r`. -/
theorem ker_obsMap_eq_invisibleSubspace (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (hP : 2 ≤ P) (hr : 2 ≤ r) (hlam₀ : 0 < lam) (hL : r - 1 ≤ L) :
    LinearMap.ker (obsMap P r L lam) = invisibleSubspace P r := by
  have hle := invisibleSubspace_le_ker_obsMap P r L lam
  have hadd := (obsMap P r L lam).finrank_range_add_finrank_ker
  have hrange := finrank_range_obsMap P r L lam hP hr hlam₀
  have hmin : min L (r - 1) = r - 1 := min_eq_right hL
  rw [hrange, hmin, finrank_euclideanSpace_fin] at hadd
  have hdim_eq : P + (P - 1) * (r - 1) + (r - 1) = P * r := by
    have hP1 : 1 ≤ P := by omega
    have hr1 : 1 ≤ r := by omega
    zify [hP1, hr1]
    ring
  have hfin_ker : Module.finrank ℝ (LinearMap.ker (obsMap P r L lam)) = r - 1 := by omega
  have hfin_inv : Module.finrank ℝ (invisibleSubspace P r) = r - 1 :=
    finrank_invisibleSubspace P r
  exact (Submodule.eq_of_le_of_finrank_eq hle (hfin_inv.trans hfin_ker.symm)).symm

/-- Nullity of the saturated observation operator:
$\dim \ker \mathcal{O}_L = r - 1$ for $L \ge r - 1$. -/
theorem finrank_ker_obsMap (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (hP : 2 ≤ P) (hr : 2 ≤ r) (hlam₀ : 0 < lam) (hL : r - 1 ≤ L) :
    Module.finrank ℝ (LinearMap.ker (obsMap P r L lam)) = r - 1 := by
  rw [ker_obsMap_eq_invisibleSubspace P r L lam hP hr hlam₀ hL,
    finrank_invisibleSubspace P r]

/-- Fine-grid vectors in `invisibleSubspace P r` are precisely those whose parent averages vanish
at every future step `t : ℕ`. -/
theorem mem_invisibleSubspace_iff_forall_parentAvg_eq_zero (P r : ℕ) [NeZero P] [NeZero r]
    (lam : ℝ) (hP : 2 ≤ P) (hr : 2 ≤ r) (hlam₀ : 0 < lam)
    (x : EuclideanSpace ℝ (Fin (P * r))) :
    x ∈ invisibleSubspace P r ↔
      ∀ t : ℕ, parentAvg P r ((upwindOp (P * r) lam ^ t) x) = 0 := by
  constructor
  · intro hx t
    exact parentAvg_eq_zero_of_mem_invisibleSubspace P r
      (upwindOp_pow_mem_invisibleSubspace P r lam t hx)
  · intro hzero
    rw [← ker_obsMap_eq_invisibleSubspace P r (r - 1) lam hP hr hlam₀ le_rfl,
      LinearMap.mem_ker]
    ext row
    rcases finProdFinEquiv.surjective row with ⟨⟨t, K⟩, rfl⟩
    rw [obsMap_apply, hzero t.1, PiLp.zero_apply, PiLp.zero_apply]

end InvisibleSubspace

section SharpFiniteDelay

private lemma fineShift_pow_apply_sub {N : ℕ} [NeZero N] (x : EuclideanSpace ℝ (Fin N))
    (s : ℕ) (i : Fin N) :
    ((fineShift N ^ s) x).ofLp i = x.ofLp (i - Fin.ofNat N s) := by
  induction s generalizing i with
  | zero =>
    have h0 : Fin.ofNat N 0 = 0 := Fin.ext (Nat.zero_mod N)
    rw [pow_zero, one_apply_eq_self, h0, sub_zero]
  | succ s ih =>
    rw [pow_succ', mul_apply_eq_comp, fineShift_apply, ih (i - 1)]
    refine congrArg x.ofLp ?_
    have hsucc : Fin.ofNat N (s + 1) = Fin.ofNat N s + 1 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one' (n := N)]
      change (s + 1) % N = (s % N + 1 % N) % N
      simp [Nat.add_mod]
    rw [hsucc, sub_sub, add_comm (1 : Fin N)]

private lemma upwindOp_pow_sum_local {N : ℕ} [NeZero N] (lam : ℝ) (t : ℕ) :
    upwindOp N lam ^ t =
      ∑ j ∈ Finset.range (t + 1),
        ((Nat.choose t j : ℝ) * (1 - lam) ^ (t - j) * lam ^ j) • (fineShift N ^ j) := by
  have hop : upwindOp N lam = lam • fineShift N + (1 - lam) • (1 : Module.End ℝ _) := by
    ext x i
    rw [upwindOp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      one_apply_eq_self, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, fineShift_apply]
    ring
  rw [hop]
  have hcomm : Commute (lam • fineShift N) ((1 - lam) • (1 : Module.End ℝ _)) :=
    ((Commute.one_right (fineShift N)).smul_left lam).smul_right (1 - lam)
  rw [hcomm.add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_pow, smul_pow, one_pow, mul_smul_comm, mul_one, smul_smul, smul_mul_assoc,
    (Nat.cast_commute (t.choose j) _).symm.eq, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul]
  congr 1
  ring

private lemma sum_eq_one_if_parent_eq {P r : ℕ} (K K₀ : Fin P) (j₀ : Fin r) :
    ∑ j : Fin r, (if finProdFinEquiv (K, j) = finProdFinEquiv (K₀, j₀) then (1 : ℝ) else 0) =
      if K = K₀ then 1 else 0 := by
  by_cases hK : K = K₀
  · subst hK
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      have hne : finProdFinEquiv (K, j) ≠ finProdFinEquiv (K, j₀) := by
        intro h
        exact hj (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ j₀) hm
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hK)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : finProdFinEquiv (K, j) ≠ finProdFinEquiv (K₀, j₀) := by
      intro h
      exact hK (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1
    simp [hne]

/-- Sharp finite-delay separation:
for every $m \le r - 2$ ($P \ge 2$, $r \ge 2$, $\lambda \ne 0$), there exist two fine-grid states
whose parent averages agree from time $0$ through $m$ and differ at time $m + 1$. -/
theorem sharp_finite_delay_separation (P r : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (hlam : lam ≠ 0) (hP : 2 ≤ P) (hr : 2 ≤ r) (m : ℕ) (hm : m ≤ r - 2) :
    ∃ x y : EuclideanSpace ℝ (Fin (P * r)),
      (∀ t ≤ m,
        parentAvg P r ((upwindOp (P * r) lam ^ t) x) =
          parentAvg P r ((upwindOp (P * r) lam ^ t) y)) ∧
      parentAvg P r ((upwindOp (P * r) lam ^ (m + 1)) x) ≠
        parentAvg P r ((upwindOp (P * r) lam ^ (m + 1)) y) := by
  have hr_pos : 0 < r := NeZero.pos r
  let ell : Fin r := ⟨r - 1 - m, by omega⟩
  let idx₀ : Fin (P * r) := finProdFinEquiv ((0 : Fin P), (0 : Fin r))
  let idx₁ : Fin (P * r) := finProdFinEquiv ((0 : Fin P), ell)
  let x : EuclideanSpace ℝ (Fin (P * r)) :=
    WithLp.toLp 2 fun idx ↦
      (if idx = idx₀ then (1 : ℝ) else 0) - (if idx = idx₁ then (1 : ℝ) else 0)
  have hshift_le : ∀ s ≤ m, parentAvg P r ((fineShift (P * r) ^ s) x) = 0 := by
    intro s hs
    have hs_lt : s < r := by omega
    have hms_lt : r - 1 - m + s < r := by omega
    have hidx₀_add : idx₀ + Fin.ofNat (P * r) s =
        finProdFinEquiv ((0 : Fin P), (⟨s, hs_lt⟩ : Fin r)) := by
      have hsPr : s < P * r := lt_of_lt_of_le hs_lt (Nat.le_mul_of_pos_left r (NeZero.pos P))
      apply Fin.ext
      rw [Fin.val_add]
      change (0 + r * 0 + s % (P * r)) % (P * r) = s + r * 0
      rw [Nat.mod_eq_of_lt hsPr]
      simp only [zero_add, mul_zero, add_zero]
      exact Nat.mod_eq_of_lt hsPr
    have hidx₁_add : idx₁ + Fin.ofNat (P * r) s =
        finProdFinEquiv ((0 : Fin P), (⟨r - 1 - m + s, hms_lt⟩ : Fin r)) := by
      have hPr : r - 1 - m + s < P * r :=
        lt_of_lt_of_le hms_lt (Nat.le_mul_of_pos_left r (NeZero.pos P))
      have hsPr : s < P * r := lt_of_lt_of_le hs_lt (Nat.le_mul_of_pos_left r (NeZero.pos P))
      apply Fin.ext
      rw [Fin.val_add]
      change (r - 1 - m + r * 0 + s % (P * r)) % (P * r) = r - 1 - m + s + r * 0
      rw [Nat.mod_eq_of_lt hsPr]
      simp only [mul_zero, add_zero]
      exact Nat.mod_eq_of_lt hPr
    ext K
    rw [parentAvg_apply, PiLp.zero_apply]
    have hsum : ∑ j : Fin r,
        ((fineShift (P * r) ^ s) x).ofLp (finProdFinEquiv (K, j)) = 0 := by
      have hterm : ∀ j : Fin r,
          ((fineShift (P * r) ^ s) x).ofLp (finProdFinEquiv (K, j)) =
            (if finProdFinEquiv (K, j) = finProdFinEquiv ((0 : Fin P), (⟨s, hs_lt⟩ : Fin r))
              then (1 : ℝ) else 0) -
            (if finProdFinEquiv (K, j) =
                finProdFinEquiv ((0 : Fin P), (⟨r - 1 - m + s, hms_lt⟩ : Fin r))
              then (1 : ℝ) else 0) := by
        intro j
        rw [fineShift_pow_apply_sub]
        have hsub0 : finProdFinEquiv (K, j) - Fin.ofNat (P * r) s = idx₀ ↔
            finProdFinEquiv (K, j) = idx₀ + Fin.ofNat (P * r) s := sub_eq_iff_eq_add
        have hsub1 : finProdFinEquiv (K, j) - Fin.ofNat (P * r) s = idx₁ ↔
            finProdFinEquiv (K, j) = idx₁ + Fin.ofNat (P * r) s := sub_eq_iff_eq_add
        change (if finProdFinEquiv (K, j) - Fin.ofNat (P * r) s = idx₀ then (1 : ℝ) else 0) -
            (if finProdFinEquiv (K, j) - Fin.ofNat (P * r) s = idx₁ then (1 : ℝ) else 0) = _
        simp_rw [hsub0, hsub1, hidx₀_add, hidx₁_add]
      simp_rw [hterm, Finset.sum_sub_distrib, sum_eq_one_if_parent_eq, sub_self]
    rw [hsum, mul_zero]
  have hupwind_le : ∀ t ≤ m, parentAvg P r ((upwindOp (P * r) lam ^ t) x) = 0 := by
    intro t ht
    rw [upwindOp_pow_sum_local]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    rw [hshift_le s (by omega), smul_zero]
  refine ⟨x, 0, ?_, ?_⟩
  · intro t ht
    rw [hupwind_le t ht, map_zero, map_zero]
  · have hm1_lt : m + 1 < r := by omega
    have hK1_lt : 1 < P := by omega
    let K₁ : Fin P := ⟨1, hK1_lt⟩
    have hK1_ne : (0 : Fin P) ≠ K₁ := by
      intro h
      have hv := congrArg Fin.val h
      simp [K₁] at hv
    have hidx₀_succ : idx₀ + Fin.ofNat (P * r) (m + 1) =
        finProdFinEquiv ((0 : Fin P), (⟨m + 1, hm1_lt⟩ : Fin r)) := by
      have hmPr : m + 1 < P * r := lt_of_lt_of_le hm1_lt (Nat.le_mul_of_pos_left r (NeZero.pos P))
      apply Fin.ext
      rw [Fin.val_add]
      change (0 + r * 0 + (m + 1) % (P * r)) % (P * r) = m + 1 + r * 0
      rw [Nat.mod_eq_of_lt hmPr]
      simp only [zero_add, mul_zero, add_zero]
      exact Nat.mod_eq_of_lt hmPr
    have hidx₁_succ : idx₁ + Fin.ofNat (P * r) (m + 1) =
        finProdFinEquiv (K₁, (0 : Fin r)) := by
      have hmPr : m + 1 < P * r := lt_of_lt_of_le hm1_lt (Nat.le_mul_of_pos_left r (NeZero.pos P))
      have hrPr : r < P * r := by nlinarith
      apply Fin.ext
      rw [Fin.val_add]
      change (r - 1 - m + r * 0 + (m + 1) % (P * r)) % (P * r) = 0 + r * 1
      rw [Nat.mod_eq_of_lt hmPr]
      have hsum_r : r - 1 - m + r * 0 + (m + 1) = r := by omega
      rw [hsum_r, Nat.mod_eq_of_lt hrPr]
      ring
    have hshift_succ0 :
        (parentAvg P r ((fineShift (P * r) ^ (m + 1)) x)).ofLp 0 = (r : ℝ)⁻¹ := by
      rw [parentAvg_apply]
      have hterm : ∀ j : Fin r,
          ((fineShift (P * r) ^ (m + 1)) x).ofLp (finProdFinEquiv ((0 : Fin P), j)) =
            (if finProdFinEquiv ((0 : Fin P), j) =
                finProdFinEquiv ((0 : Fin P), (⟨m + 1, hm1_lt⟩ : Fin r))
              then (1 : ℝ) else 0) -
            (if finProdFinEquiv ((0 : Fin P), j) = finProdFinEquiv (K₁, (0 : Fin r))
              then (1 : ℝ) else 0) := by
        intro j
        rw [fineShift_pow_apply_sub]
        have hsub0 : finProdFinEquiv ((0 : Fin P), j) - Fin.ofNat (P * r) (m + 1) = idx₀ ↔
            finProdFinEquiv ((0 : Fin P), j) = idx₀ + Fin.ofNat (P * r) (m + 1) :=
          sub_eq_iff_eq_add
        have hsub1 : finProdFinEquiv ((0 : Fin P), j) - Fin.ofNat (P * r) (m + 1) = idx₁ ↔
            finProdFinEquiv ((0 : Fin P), j) = idx₁ + Fin.ofNat (P * r) (m + 1) :=
          sub_eq_iff_eq_add
        change (if finProdFinEquiv ((0 : Fin P), j) - Fin.ofNat (P * r) (m + 1) = idx₀
              then (1 : ℝ) else 0) -
            (if finProdFinEquiv ((0 : Fin P), j) - Fin.ofNat (P * r) (m + 1) = idx₁
              then (1 : ℝ) else 0) = _
        simp_rw [hsub0, hsub1, hidx₀_succ, hidx₁_succ]
      simp_rw [hterm, Finset.sum_sub_distrib, sum_eq_one_if_parent_eq]
      simp [hK1_ne]
    intro heq
    have heq0 := congrArg (fun v : EuclideanSpace ℝ (Fin P) ↦ v.ofLp 0) heq
    rw [map_zero, map_zero, PiLp.zero_apply] at heq0
    rw [upwindOp_pow_sum_local] at heq0
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at heq0
    rw [Finset.sum_range_succ] at heq0
    have hprev0 : ∑ s ∈ Finset.range (m + 1),
        (Nat.choose (m + 1) s : ℝ) * (1 - lam) ^ (m + 1 - s) * lam ^ s *
          (parentAvg P r ((fineShift (P * r) ^ s) x)).ofLp 0 = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      rw [hshift_le s (by omega), PiLp.zero_apply, mul_zero]
    rw [hprev0, zero_add, hshift_succ0, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
      mul_one, one_mul] at heq0
    have hr0 : (r : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne r))
    exact mul_ne_zero (pow_ne_zero (m + 1) hlam) hr0 heq0

/-- Saturated parent-average uniqueness:
if two fine-grid states have identical parent averages for $0 \le t \le r - 1$, then their
parent-average histories agree for all $t \ge 0$. -/
theorem saturated_history_uniqueness (P r : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (x y : EuclideanSpace ℝ (Fin (P * r)))
    (h : ∀ t ≤ r - 1,
      parentAvg P r ((upwindOp (P * r) lam ^ t) x) =
        parentAvg P r ((upwindOp (P * r) lam ^ t) y)) :
    ∀ t : ℕ,
      parentAvg P r ((upwindOp (P * r) lam ^ t) x) =
        parentAvg P r ((upwindOp (P * r) lam ^ t) y) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases htr : t ≤ r - 1
    · exact h t htr
    · have hr_pos : 0 < r := NeZero.pos r
      have hrt : r ≤ t := by omega
      let n := t - r
      have hnr : n + r = t := Nat.sub_add_cancel hrt
      rw [← hnr, saturated_parentAvg_recurrence P r lam n x,
        saturated_parentAvg_recurrence P r lam n y]
      have hn : parentAvg P r ((upwindOp (P * r) lam ^ n) x) =
          parentAvg P r ((upwindOp (P * r) lam ^ n) y) := ih n (by omega)
      have hj : ∀ j : Fin r,
          parentAvg P r ((upwindOp (P * r) lam ^ (n + j.1)) x) =
            parentAvg P r ((upwindOp (P * r) lam ^ (n + j.1)) y) := fun j ↦
        ih (n + j.1) (by have := j.isLt; omega)
      rw [hn]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hj j]

end SharpFiniteDelay

section PeriodicGaugeAndCollar

/-- Adding any spatially uniform constant face flux leaves `periodicDiff P` unchanged. -/
theorem periodicDiff_add_const (P : ℕ) [NeZero P]
    (phi : EuclideanSpace ℝ (Fin P)) (c : ℝ) :
    periodicDiff P (phi + WithLp.toLp 2 fun _ : Fin P ↦ c) = periodicDiff P phi := by
  ext K
  rw [periodicDiff_apply, periodicDiff_apply, PiLp.add_apply, PiLp.add_apply]
  change phi.ofLp K + c - (phi.ofLp (K - 1) + c) = phi.ofLp K - phi.ofLp (K - 1)
  ring

/-- Kernel of the periodic divergence `periodicDiff P` is the 1-dimensional span of the all-ones
vector. -/
theorem ker_periodicDiff_eq_span_constOne (P : ℕ) [NeZero P] :
    LinearMap.ker (periodicDiff P) =
      Submodule.span ℝ {WithLp.toLp 2 fun _ : Fin P ↦ (1 : ℝ)} := by
  let oneVec : EuclideanSpace ℝ (Fin P) := WithLp.toLp 2 fun _ : Fin P ↦ (1 : ℝ)
  apply le_antisymm
  · intro phi hphi
    rw [LinearMap.mem_ker] at hphi
    have hstep : ∀ K : Fin P, phi.ofLp K = phi.ofLp (K - 1) := fun K ↦ by
      have hK := congrArg (fun v : EuclideanSpace ℝ (Fin P) ↦ v.ofLp K) hphi
      rw [periodicDiff_apply, PiLp.zero_apply, sub_eq_zero] at hK
      exact hK
    have hconst : ∀ n : ℕ, phi.ofLp (Fin.ofNat P n) = phi.ofLp 0 := by
      intro n
      induction n with
      | zero =>
        have h0 : Fin.ofNat P 0 = 0 := Fin.ext (Nat.zero_mod P)
        rw [h0]
      | succ n ih =>
        have hpred : Fin.ofNat P (n + 1) - 1 = Fin.ofNat P n := by
          rw [sub_eq_iff_eq_add]
          apply Fin.ext
          rw [Fin.val_add, Fin.val_one' (n := P)]
          change (n + 1) % P = (n % P + 1 % P) % P
          simp [Nat.add_mod]
        rw [hstep (Fin.ofNat P (n + 1)), hpred, ih]
    have hphi_eq : phi = phi.ofLp 0 • oneVec := by
      ext K
      have hK : K = Fin.ofNat P K.1 := Fin.ext (Nat.mod_eq_of_lt K.isLt).symm
      rw [PiLp.smul_apply, smul_eq_mul]
      change phi.ofLp K = phi.ofLp 0 * 1
      rw [hK, hconst K.1, mul_one]
    rw [hphi_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton oneVec))
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
    ext K
    rw [periodicDiff_apply, PiLp.zero_apply]
    change (1 : ℝ) - 1 = 0
    ring

/-- Nullity of `periodicDiff P` is `1`, corresponding to the spatially uniform periodic flux
gauge. -/
theorem finrank_ker_periodicDiff (P : ℕ) [NeZero P] :
    Module.finrank ℝ (LinearMap.ker (periodicDiff P)) = 1 := by
  let oneVec : EuclideanSpace ℝ (Fin P) := WithLp.toLp 2 fun _ : Fin P ↦ (1 : ℝ)
  have hne : oneVec ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin P) ↦ v.ofLp 0) h
    change (1 : ℝ) = 0 at h0
    exact one_ne_zero h0
  rw [ker_periodicDiff_eq_span_constOne P]
  exact finrank_span_singleton hne

/-- The one-step parent-average update `parentAvg_upwindOp_succ` is invariant under shifting
`outflowFlux P r lam t x` by any spatially uniform constant `c`. -/
theorem parentAvg_upwindOp_succ_gauge_invariant (P r : ℕ) [NeZero P] [NeZero r]
    (lam : ℝ) (t : ℕ) (x : EuclideanSpace ℝ (Fin (P * r))) (c : ℝ) :
    parentAvg P r ((upwindOp (P * r) lam ^ (t + 1)) x) =
      parentAvg P r ((upwindOp (P * r) lam ^ t) x) -
        (r : ℝ)⁻¹ •
          periodicDiff P (outflowFlux P r lam t x + WithLp.toLp 2 fun _ : Fin P ↦ c) := by
  rw [periodicDiff_add_const, ← parentAvg_upwindOp_succ]

/-- The invertible triangular matrix `(collarToQueueMatrix q lam)⁻¹` recovers `rightCollar r q u`
from `rawLocalQueue r q lam u` whenever `lam ≠ 0`. -/
theorem rawLocalQueue_inv_eq_rightCollar (r q : ℕ) [NeZero r] {lam : ℝ} (hlam : lam ≠ 0)
    (u : EuclideanSpace ℝ (Fin r)) :
    Matrix.toEuclideanLin (collarToQueueMatrix q lam)⁻¹ (rawLocalQueue r q lam u) =
      rightCollar r q u := by
  have hdet : (collarToQueueMatrix q lam).det ≠ 0 :=
    (isUnit_det_collarToQueueMatrix q hlam).ne_zero
  rw [rawLocalQueue_def, LinearMap.comp_apply, ← Matrix.toEuclideanCLE_apply _ hdet,
    ← Matrix.toEuclideanCLE_symm_apply _ hdet, ContinuousLinearEquiv.symm_apply_apply]

/-- Recovering the $0$-th child cell `x_{K, 0}` from `parentAvg P r x` and the `(r - 1)`-entry
`rightCollar r (r - 1) (parentSlice P r K x)`. -/
theorem child_zero_eq_sub_sum_rightCollar (P r : ℕ) [NeZero r]
    (x : EuclideanSpace ℝ (Fin (P * r))) (K : Fin P) :
    x.ofLp (finProdFinEquiv (K, 0)) =
      (r : ℝ) * (parentAvg P r x).ofLp K -
        ∑ j : Fin (r - 1), (rightCollar r (r - 1) (parentSlice P r K x)).ofLp j := by
  have hr_pos : 0 < r := NeZero.pos r
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hR : (r : ℝ) * (parentAvg P r x).ofLp K =
      ∑ j : Fin r, x.ofLp (finProdFinEquiv (K, j)) := by
    rw [parentAvg_apply, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
  have hsplit : ∑ j : Fin r, x.ofLp (finProdFinEquiv (K, j)) =
      x.ofLp (finProdFinEquiv (K, 0)) +
        ∑ j ∈ (Finset.univ : Finset (Fin r)).erase 0, x.ofLp (finProdFinEquiv (K, j)) :=
    (Finset.add_sum_erase Finset.univ (fun j : Fin r ↦ x.ofLp (finProdFinEquiv (K, j)))
      (Finset.mem_univ (0 : Fin r))).symm
  have hcol : ∑ j : Fin (r - 1), (rightCollar r (r - 1) (parentSlice P r K x)).ofLp j =
      ∑ j ∈ (Finset.univ : Finset (Fin r)).erase 0, x.ofLp (finProdFinEquiv (K, j)) := by
    refine Finset.sum_bij (fun (j : Fin (r - 1)) _ ↦ ⟨r - 1 - j.1, by omega⟩)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ _⟩)
      (fun j₁ _ j₂ _ heq ↦ Fin.ext (by have hv := congrArg Fin.val heq; dsimp at hv; omega))
      (fun a ha ↦ ⟨⟨r - 1 - a.1, by
        have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
        have ha_pos : 0 < a.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne ha0)
        omega⟩, Finset.mem_univ _, Fin.ext (by
          have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
          have ha_pos : 0 < a.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne ha0)
          dsimp
          omega)⟩)
      (fun j _ ↦ ?_)
    rw [rightCollar_apply, parentSlice_apply]
  rw [hR, hsplit, hcol]
  ring

/-- Linear map sending a `q`-step sequence of periodic interface flux vectors
`Φ : Fin q → EuclideanSpace ℝ (Fin P)` to its anchored flux-divergence queue in
`EuclideanSpace ℝ (Fin (q * (P - 1)))`. -/
noncomputable def queueAnchorMap (P q : ℕ) [NeZero P] :
    (Fin q → EuclideanSpace ℝ (Fin P)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (q * (P - 1))) where
  toFun Φ := WithLp.toLp 2 fun idx : Fin (q * (P - 1)) ↦
    let p := finProdFinEquiv.symm idx
    (anchorDrop P (periodicDiff P (Φ p.1))).ofLp p.2
  map_add' Φ₁ Φ₂ := by ext idx; simp
  map_smul' c Φ := by ext idx; simp

/-- Definitional unfolding of `queueAnchorMap`. -/
theorem queueAnchorMap_def (P q : ℕ) [NeZero P] :
    queueAnchorMap P q =
      { toFun := fun Φ ↦ WithLp.toLp 2 fun idx : Fin (q * (P - 1)) ↦
          let p := finProdFinEquiv.symm idx
          (anchorDrop P (periodicDiff P (Φ p.1))).ofLp p.2
        map_add' := fun _ _ ↦ by ext idx; simp
        map_smul' := fun _ _ ↦ by ext idx; simp } := by rfl

/-- Block `(t, K)` coordinate of `queueAnchorMap`. -/
@[simp, grind =]
theorem queueAnchorMap_apply (P q : ℕ) [NeZero P] (Φ : Fin q → EuclideanSpace ℝ (Fin P))
    (t : Fin q) (K : Fin (P - 1)) :
    (queueAnchorMap P q Φ).ofLp (finProdFinEquiv (t, K)) =
      (anchorDrop P (periodicDiff P (Φ t))).ofLp K := by
  dsimp [queueAnchorMap]
  rw [Equiv.symm_apply_apply]

/-- Applying `queueAnchorMap` to the realized flux sequence `fun t ↦ outflowFlux P r lam t.1 x`
yields `anchoredQueue P r q lam x`. -/
theorem queueAnchorMap_outflowFlux (P r q : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin (P * r))) :
    queueAnchorMap P q (fun t : Fin q ↦ outflowFlux P r lam t.1 x) =
      anchoredQueue P r q lam x := by
  ext idx
  rcases finProdFinEquiv.surjective idx with ⟨⟨t, K⟩, rfl⟩
  rw [queueAnchorMap_apply, anchoredQueue_apply]

/-- Kernel of `queueAnchorMap P q` consists precisely of sequences of spatially constant flux
vectors. -/
theorem mem_ker_queueAnchorMap_iff (P q : ℕ) [NeZero P]
    (Φ : Fin q → EuclideanSpace ℝ (Fin P)) :
    Φ ∈ LinearMap.ker (queueAnchorMap P q) ↔
      ∀ t : Fin q, Φ t ∈ Submodule.span ℝ {WithLp.toLp 2 fun _ : Fin P ↦ (1 : ℝ)} := by
  rw [LinearMap.mem_ker, ← forall_congr' fun t ↦ by
    rw [← ker_periodicDiff_eq_span_constOne P, LinearMap.mem_ker]]
  constructor
  · intro h t
    have hdrop : anchorDrop P (periodicDiff P (Φ t)) = 0 := by
      ext K
      have hK := congrArg (fun w : EuclideanSpace ℝ (Fin (q * (P - 1))) ↦
        w.ofLp (finProdFinEquiv (t, K))) h
      rw [queueAnchorMap_apply, PiLp.zero_apply] at hK
      exact hK
    rw [← anchorLift_anchorDrop_of_sum_eq_zero (sum_periodicDiff (Φ t)), hdrop, map_zero]
  · intro h
    ext idx
    rcases finProdFinEquiv.surjective idx with ⟨⟨t, K⟩, rfl⟩
    rw [queueAnchorMap_apply, h t, map_zero, PiLp.zero_apply, PiLp.zero_apply]

/-- Kernel dimension of `queueAnchorMap P q` is `q`, one constant gauge mode per queue time step. -/
theorem finrank_ker_queueAnchorMap (P q : ℕ) [NeZero P] :
    Module.finrank ℝ (LinearMap.ker (queueAnchorMap P q)) = q := by
  let oneVec : EuclideanSpace ℝ (Fin P) := WithLp.toLp 2 fun _ : Fin P ↦ (1 : ℝ)
  let e : LinearMap.ker (queueAnchorMap P q) ≃ₗ[ℝ] (Fin q → ℝ) :=
    { toFun := fun Φ t ↦ (Φ.1 t).ofLp 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦
        ⟨fun t ↦ c t • oneVec, (mem_ker_queueAnchorMap_iff P q _).mpr fun t ↦
          Submodule.smul_mem _ (c t) (Submodule.subset_span (Set.mem_singleton oneVec))⟩
      left_inv := fun Φ ↦ by
        have hker := (mem_ker_queueAnchorMap_iff P q Φ.1).mp Φ.2
        apply Subtype.ext
        ext t K
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hker t)
        have ha' : Φ.1 t = a • oneVec := ha.symm
        have h0 : (Φ.1 t).ofLp 0 = a := by
          rw [ha', PiLp.smul_apply, smul_eq_mul]
          change a * 1 = a
          ring
        change (Φ.1 t).ofLp 0 * oneVec.ofLp K = (Φ.1 t).ofLp K
        rw [h0, ha', PiLp.smul_apply, smul_eq_mul]
      right_inv := fun c ↦ by
        ext t
        change (c t • oneVec).ofLp 0 = c t
        rw [PiLp.smul_apply, smul_eq_mul]
        change c t * 1 = c t
        ring }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Saturated memory and periodic gauge:
at saturation (`r - 1 ≤ L`), product-local continuous encoders require `m K ≥ r - 1`,
`rawLocalQueue r (r - 1) lam` recovers the `r - 1` right-collar values (and together with
`parentAvg` recovers child `0`), while centralized `anchoredQueue` attains excess memory
dimension `(P - 1) * (r - 1)`, saving `r - 1` coordinates corresponding precisely to the
`r - 1` constant flux-gauge modes in `LinearMap.ker (queueAnchorMap P (r - 1))`. -/
theorem saturated_collar_recovery_and_gauge (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (hP : 2 ≤ P) (hr : 2 ≤ r) (hlam₀ : 0 < lam) (hL : r - 1 ≤ L) :
    (∀ (Ω_K : Fin P → Set (EuclideanSpace ℝ (Fin r))),
      (∀ K, IsOpen (Ω_K K) ∧ (Ω_K K).Nonempty) →
      ∀ (m : Fin P → ℕ)
        (M_K : ∀ K : Fin P, EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin (m K))),
      (∀ K, ContinuousOn (M_K K) (Ω_K K)) →
      ∀ (G : EuclideanSpace ℝ (Fin P) × (∀ K : Fin P, EuclideanSpace ℝ (Fin (m K))) →
          EuclideanSpace ℝ (Fin ((L + 1) * P))),
      (∀ x ∈ {x : EuclideanSpace ℝ (Fin (P * r)) | ∀ K, parentSlice P r K x ∈ Ω_K K},
        obsMap P r L lam x = G (parentAvg P r x, fun K ↦ M_K K (parentSlice P r K x))) →
      ∀ K : Fin P, r - 1 ≤ m K) ∧
    (∀ (x : EuclideanSpace ℝ (Fin (P * r))) (K : Fin P),
      Matrix.toEuclideanLin (collarToQueueMatrix (r - 1) lam)⁻¹
        (rawLocalQueue r (r - 1) lam (parentSlice P r K x)) =
        rightCollar r (r - 1) (parentSlice P r K x) ∧
      Matrix.toEuclideanLin (collarToQueueMatrix (r - 1) lam)⁻¹
        (WithLp.toLp 2 fun t : Fin (r - 1) ↦ (outflowFlux P r lam t.1 x).ofLp K) =
        rightCollar r (r - 1) (parentSlice P r K x) ∧
      x.ofLp (finProdFinEquiv (K, 0)) =
        (r : ℝ) * (parentAvg P r x).ofLp K -
          ∑ j : Fin (r - 1), (rightCollar r (r - 1) (parentSlice P r K x)).ofLp j) ∧
    (∀ Ω : Set (EuclideanSpace ℝ (Fin (P * r))),
      IsOpen Ω → Ω.Nonempty → excessMemoryDim P r L lam Ω = (P - 1) * (r - 1)) ∧
    P * (r - 1) - (P - 1) * (r - 1) = r - 1 ∧
    Module.finrank ℝ (LinearMap.ker (queueAnchorMap P (r - 1))) = r - 1 := by
  have hmin : min L (r - 1) = r - 1 := min_eq_right hL
  refine ⟨?_, ?_, ?_, ?_, finrank_ker_queueAnchorMap P (r - 1)⟩
  · intro Ω_K hΩ_K m M_K hM_cont G hG K
    have hlb := productLocal_encoder_lower_bound P r L lam hP hlam₀ Ω_K hΩ_K m M_K hM_cont G hG K
    rwa [hmin] at hlb
  · intro x K
    have hraw := rawLocalQueue_inv_eq_rightCollar r (r - 1) hlam₀.ne' (parentSlice P r K x)
    have hflux_eq : (WithLp.toLp 2 fun t : Fin (r - 1) ↦ (outflowFlux P r lam t.1 x).ofLp K) =
        rawLocalQueue r (r - 1) lam (parentSlice P r K x) := by
      ext t
      exact outflow_eq_rawLocalQueue P r (r - 1) lam (Nat.sub_le r 1) x K t
    refine ⟨hraw, ?_, child_zero_eq_sub_sum_rightCollar P r x K⟩
    rw [hflux_eq]
    exact hraw
  · intro Ω hΩ_open hΩ_ne
    have hdim := excessMemoryDim_eq P r L lam hP hr hlam₀ hΩ_open hΩ_ne
    rwa [hmin] at hdim
  · have hP1 : 1 ≤ P := by omega
    have hr1 : 1 ≤ r := by omega
    zify [hP1, hr1, show (P - 1) * (r - 1) ≤ P * (r - 1) from Nat.mul_le_mul_right _ (by omega)]
    ring

end PeriodicGaugeAndCollar

section AutonomousState

/-- Autonomous saturated predictive state
$Z_n = (y_n, J B \Phi_n, \dots, J B \Phi_{n+r-2}) \in \mathbb{R}^{P + (r - 1)(P - 1)}$
at time step `n`. -/
noncomputable def satState (P r : ℕ) [NeZero P] [NeZero r] (lam : ℝ) (n : ℕ) :
    EuclideanSpace ℝ (Fin (P * r)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (P + (r - 1) * (P - 1))) where
  toFun x := WithLp.toLp 2 (Fin.append
    (parentAvg P r ((upwindOp (P * r) lam ^ n) x)).ofLp
    fun idx : Fin ((r - 1) * (P - 1)) ↦
      let p := finProdFinEquiv.symm idx
      (anchorDrop P (periodicDiff P (outflowFlux P r lam (n + p.1.1) x))).ofLp p.2)
  map_add' x y := by
    ext i
    refine Fin.addCases (fun K ↦ ?_) (fun idx ↦ ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  map_smul' c x := by
    ext i
    refine Fin.addCases (fun K ↦ ?_) (fun idx ↦ ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right]

/-- Definitional unfolding of `satState`. -/
theorem satState_def (P r : ℕ) [NeZero P] [NeZero r] (lam : ℝ) (n : ℕ) :
    satState P r lam n =
      { toFun := fun x ↦ WithLp.toLp 2 (Fin.append
          (parentAvg P r ((upwindOp (P * r) lam ^ n) x)).ofLp
          fun idx : Fin ((r - 1) * (P - 1)) ↦
            let p := finProdFinEquiv.symm idx
            (anchorDrop P (periodicDiff P (outflowFlux P r lam (n + p.1.1) x))).ofLp p.2)
        map_add' := fun x y ↦ by
          ext i
          refine Fin.addCases (fun K ↦ ?_) (fun idx ↦ ?_) i
          · simp [Fin.append_left]
          · simp [Fin.append_right]
        map_smul' := fun c x ↦ by
          ext i
          refine Fin.addCases (fun K ↦ ?_) (fun idx ↦ ?_) i
          · simp [Fin.append_left]
          · simp [Fin.append_right] } := by rfl

/-- Parent-average block coordinate of `satState`. -/
@[simp, grind =]
theorem satState_apply_parent (P r : ℕ) [NeZero P] [NeZero r] (lam : ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (P * r))) (K : Fin P) :
    (satState P r lam n x).ofLp (Fin.castAdd ((r - 1) * (P - 1)) K) =
      (parentAvg P r ((upwindOp (P * r) lam ^ n) x)).ofLp K := by
  dsimp [satState]
  rw [Fin.append_left]

/-- Queue block `(t, K)` coordinate of `satState`. -/
@[simp, grind =]
theorem satState_apply_queue (P r : ℕ) [NeZero P] [NeZero r] (lam : ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (P * r))) (t : Fin (r - 1)) (K : Fin (P - 1)) :
    (satState P r lam n x).ofLp (Fin.natAdd P (finProdFinEquiv (t, K))) =
      (anchorDrop P (periodicDiff P (outflowFlux P r lam (n + t.1) x))).ofLp K := by
  dsimp [satState]
  rw [Fin.append_right, Equiv.symm_apply_apply]

/-- Linear output readout extracting the parent-average component `y_n` from `satState`. -/
noncomputable def satStateOutput (P r : ℕ) :
    EuclideanSpace ℝ (Fin (P + (r - 1) * (P - 1))) →ₗ[ℝ] EuclideanSpace ℝ (Fin P) where
  toFun z := WithLp.toLp 2 fun K : Fin P ↦ z.ofLp (Fin.castAdd ((r - 1) * (P - 1)) K)
  map_add' _ _ := by ext K; simp
  map_smul' _ _ := by ext K; simp

/-- Definitional unfolding of `satStateOutput`. -/
theorem satStateOutput_def (P r : ℕ) :
    satStateOutput P r =
      { toFun := fun z ↦
          WithLp.toLp 2 fun K : Fin P ↦ z.ofLp (Fin.castAdd ((r - 1) * (P - 1)) K)
        map_add' := fun _ _ ↦ by ext K; simp
        map_smul' := fun _ _ ↦ by ext K; simp } := by rfl

/-- Coordinatewise action of `satStateOutput`. -/
@[simp, grind =]
theorem satStateOutput_apply (P r : ℕ)
    (z : EuclideanSpace ℝ (Fin (P + (r - 1) * (P - 1)))) (K : Fin P) :
    (satStateOutput P r z).ofLp K = z.ofLp (Fin.castAdd ((r - 1) * (P - 1)) K) := by rfl

/-- `satStateOutput` recovers `parentAvg P r ((upwindOp (P * r) lam ^ n) x)` from
`satState P r lam n x`. -/
@[simp]
theorem satStateOutput_satState (P r : ℕ) [NeZero P] [NeZero r] (lam : ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (P * r))) :
    satStateOutput P r (satState P r lam n x) =
      parentAvg P r ((upwindOp (P * r) lam ^ n) x) := by
  ext K
  rw [satStateOutput_apply, satState_apply_parent]

private noncomputable def satQueueSlot (P r : ℕ) (t : Fin (r - 1)) :
    EuclideanSpace ℝ (Fin (P + (r - 1) * (P - 1))) →ₗ[ℝ] EuclideanSpace ℝ (Fin (P - 1)) where
  toFun z := WithLp.toLp 2 fun K : Fin (P - 1) ↦ z.ofLp (Fin.natAdd P (finProdFinEquiv (t, K)))
  map_add' _ _ := by ext K; simp
  map_smul' _ _ := by ext K; simp

private lemma satQueueSlot_apply (P r : ℕ) (t : Fin (r - 1))
    (z : EuclideanSpace ℝ (Fin (P + (r - 1) * (P - 1)))) (K : Fin (P - 1)) :
    (satQueueSlot P r t z).ofLp K = z.ofLp (Fin.natAdd P (finProdFinEquiv (t, K))) := by rfl

private noncomputable def satReconY (P r : ℕ) [NeZero P] [NeZero r] :
    ℕ → EuclideanSpace ℝ (Fin (P + (r - 1) * (P - 1))) →ₗ[ℝ] EuclideanSpace ℝ (Fin P)
  | 0 => satStateOutput P r
  | t + 1 =>
    if ht : t < r - 1 then
      satReconY P r t - (r : ℝ)⁻¹ • (anchorLift P ∘ₗ satQueueSlot P r ⟨t, ht⟩)
    else 0

private noncomputable def satNextY (P r : ℕ) [NeZero P] [NeZero r] (lam : ℝ) :
    EuclideanSpace ℝ (Fin (P + (r - 1) * (P - 1))) →ₗ[ℝ] EuclideanSpace ℝ (Fin P) :=
  lam ^ r • (parentShift P ∘ₗ satReconY P r 0) -
    ∑ j : Fin r, ((Nat.choose r j.1 : ℝ) * (-(1 - lam)) ^ (r - j.1)) • satReconY P r j.1

private noncomputable def satNewTail (P r : ℕ) [NeZero P] [NeZero r] (lam : ℝ) :
    EuclideanSpace ℝ (Fin (P + (r - 1) * (P - 1))) →ₗ[ℝ] EuclideanSpace ℝ (Fin (P - 1)) :=
  anchorDrop P ∘ₗ ((r : ℝ) • (satReconY P r (r - 1) - satNextY P r lam))

private noncomputable def satUpdateMap (P r : ℕ) [NeZero P] [NeZero r] (lam : ℝ) :
    EuclideanSpace ℝ (Fin (P + (r - 1) * (P - 1))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (P + (r - 1) * (P - 1))) where
  toFun z := WithLp.toLp 2 (Fin.append (satReconY P r 1 z).ofLp
    fun idx : Fin ((r - 1) * (P - 1)) ↦
      let p := finProdFinEquiv.symm idx
      if ht : p.1.1 + 1 < r - 1 then
        (satQueueSlot P r ⟨p.1.1 + 1, ht⟩ z).ofLp p.2
      else
        (satNewTail P r lam z).ofLp p.2)
  map_add' z₁ z₂ := by
    ext i
    refine Fin.addCases (fun K ↦ ?_) (fun idx ↦ ?_) i
    · simp only [Fin.append_left, map_add, PiLp.add_apply]
    · simp only [Fin.append_right, PiLp.add_apply]
      split_ifs <;> simp only [map_add, PiLp.add_apply]
  map_smul' c z := by
    ext i
    refine Fin.addCases (fun K ↦ ?_) (fun idx ↦ ?_) i
    · simp only [Fin.append_left, map_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    · simp only [Fin.append_right, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> simp only [map_smul, PiLp.smul_apply, smul_eq_mul]

private lemma satUpdateMap_apply_parent (P r : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin (P + (r - 1) * (P - 1)))) (K : Fin P) :
    (satUpdateMap P r lam z).ofLp (Fin.castAdd ((r - 1) * (P - 1)) K) =
      (satReconY P r 1 z).ofLp K := by
  dsimp [satUpdateMap]
  rw [Fin.append_left]

private lemma satUpdateMap_apply_queue (P r : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin (P + (r - 1) * (P - 1))))
    (t : Fin (r - 1)) (K : Fin (P - 1)) :
    (satUpdateMap P r lam z).ofLp (Fin.natAdd P (finProdFinEquiv (t, K))) =
      if ht : t.1 + 1 < r - 1 then
        (satQueueSlot P r ⟨t.1 + 1, ht⟩ z).ofLp K
      else
        (satNewTail P r lam z).ofLp K := by
  dsimp [satUpdateMap]
  rw [Fin.append_right, Equiv.symm_apply_apply]

private lemma satReconY_satState (P r : ℕ) [NeZero P] [NeZero r] (lam : ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (P * r))) :
    ∀ t ≤ r - 1,
      satReconY P r t (satState P r lam n x) =
        parentAvg P r ((upwindOp (P * r) lam ^ (n + t)) x) := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [satReconY, satStateOutput_satState, add_zero]
  | succ t ih =>
    intro ht1
    have ht : t < r - 1 := ht1
    rw [satReconY]
    simp only [ht, ↓reduceDIte, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    have hslot : satQueueSlot P r ⟨t, ht⟩ (satState P r lam n x) =
        anchorDrop P (periodicDiff P (outflowFlux P r lam (n + t) x)) := by
      ext K
      rw [satQueueSlot_apply, satState_apply_queue]
    rw [ih (Nat.le_of_lt ht), hslot, anchorLift_anchorDrop_of_sum_eq_zero (sum_periodicDiff _),
      ← parentAvg_upwindOp_succ, add_assoc]

private lemma satNextY_satState (P r : ℕ) [NeZero P] [NeZero r] (lam : ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (P * r))) :
    satNextY P r lam (satState P r lam n x) =
      parentAvg P r ((upwindOp (P * r) lam ^ (n + r)) x) := by
  rw [satNextY, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, satReconY_satState P r lam n x 0 (Nat.zero_le _), add_zero]
  have hsum : ∑ j : Fin r,
      (((Nat.choose r j.1 : ℝ) * (-(1 - lam)) ^ (r - j.1)) • satReconY P r j.1)
        (satState P r lam n x) =
      ∑ j : Fin r, ((Nat.choose r j.1 : ℝ) * (-(1 - lam)) ^ (r - j.1)) •
        parentAvg P r ((upwindOp (P * r) lam ^ (n + j.1)) x) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.smul_apply, satReconY_satState P r lam n x j.1 (Nat.le_pred_of_lt j.isLt)]
  rw [hsum, ← saturated_parentAvg_recurrence P r lam n x]

private lemma satNewTail_satState (P r : ℕ) [NeZero P] [NeZero r] (lam : ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (P * r))) :
    satNewTail P r lam (satState P r lam n x) =
      anchorDrop P (periodicDiff P (outflowFlux P r lam (n + (r - 1)) x)) := by
  have hr_pos : 0 < r := NeZero.pos r
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hnr : n + (r - 1) + 1 = n + r := by omega
  rw [satNewTail, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    satReconY_satState P r lam n x (r - 1) le_rfl, satNextY_satState]
  have hstep := parentAvg_upwindOp_succ P r lam (n + (r - 1)) x
  rw [hnr] at hstep
  have hdiff : parentAvg P r ((upwindOp (P * r) lam ^ (n + (r - 1))) x) -
      parentAvg P r ((upwindOp (P * r) lam ^ (n + r)) x) =
      (r : ℝ)⁻¹ • periodicDiff P (outflowFlux P r lam (n + (r - 1)) x) := by
    rw [hstep]
    abel
  rw [hdiff, smul_smul, mul_inv_cancel₀ hr0, one_smul]

/-- Autonomous saturated predictive state:
there exists a fixed linear map $\mathcal{F}$ (depending only on `P`, `r`, `lam`) advancing
`satState P r lam n x` via $Z_{n+1} = \mathcal{F} Z_n$ for all $n \ge 0$, without revisiting the
fine-grid state `x`. -/
theorem autonomous_satState_update (P r : ℕ) [NeZero P] [NeZero r] (hr : 2 ≤ r) (lam : ℝ) :
    ∃ F : EuclideanSpace ℝ (Fin (P + (r - 1) * (P - 1))) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (P + (r - 1) * (P - 1))),
      (∀ n (x : EuclideanSpace ℝ (Fin (P * r))),
        satState P r lam (n + 1) x = F (satState P r lam n x)) ∧
      (∀ n (x : EuclideanSpace ℝ (Fin (P * r))),
        parentAvg P r ((upwindOp (P * r) lam ^ n) x) =
          satStateOutput P r ((F ^ n) (satState P r lam 0 x))) := by
  have hstep : ∀ n (x : EuclideanSpace ℝ (Fin (P * r))),
      satState P r lam (n + 1) x = satUpdateMap P r lam (satState P r lam n x) := by
    intro n x
    ext i
    refine Fin.addCases (fun K ↦ ?_) (fun idx ↦ ?_) i
    · rw [satState_apply_parent, satUpdateMap_apply_parent,
        satReconY_satState P r lam n x 1 (by omega)]
    · rcases finProdFinEquiv.surjective idx with ⟨⟨t, K⟩, rfl⟩
      rw [satState_apply_queue, satUpdateMap_apply_queue]
      by_cases ht : t.1 + 1 < r - 1
      · simp only [ht, ↓reduceDIte]
        rw [satQueueSlot_apply, satState_apply_queue]
        have hidx : n + (t.1 + 1) = n + 1 + t.1 := by omega
        rw [hidx]
      · simp only [ht, ↓reduceDIte]
        rw [satNewTail_satState]
        have hidx : n + (r - 1) = n + 1 + t.1 := by have := t.isLt; omega
        rw [hidx]
  have hpow : ∀ n (x : EuclideanSpace ℝ (Fin (P * r))),
      (satUpdateMap P r lam ^ n) (satState P r lam 0 x) = satState P r lam n x := by
    intro n x
    induction n with
    | zero => rw [pow_zero, one_apply_eq_self]
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, hstep n x]
  refine ⟨satUpdateMap P r lam, hstep, fun n x ↦ ?_⟩
  rw [hpow n x, satStateOutput_satState]

end AutonomousState

section MinimalAutonomousDimension

private lemma satState_dim_eq (P r : ℕ) [NeZero P] [NeZero r] :
    P + (r - 1) * (P - 1) = P * r - r + 1 := by
  have hP1 : 1 ≤ P := NeZero.pos P
  have hr1 : 1 ≤ r := NeZero.pos r
  have hPr : r ≤ P * r := Nat.le_mul_of_pos_left r hP1
  zify [hP1, hr1, hPr]
  ring

private lemma linearMap_pow_apply_eq_iterate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : V →ₗ[ℝ] V) (n : ℕ) (z : V) : (F ^ n) z = (F^[n]) z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply', ih]

/-- Minimal autonomous predictive-state dimension:
any continuous autonomous representation `R A_\lambda^n x = H_out (F^[n] (E x))` on a domain
`Ω` containing a nonempty open set requires latent dimension
`d ≥ rank O_{r-1} = P * r - r + 1`. -/
theorem minimal_autonomous_dimension (P r d : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (hP : 2 ≤ P) (hr : 2 ≤ r) (hlam₀ : 0 < lam)
    {Ω : Set (EuclideanSpace ℝ (Fin (P * r)))}
    (hΩ : ∃ U ⊆ Ω, IsOpen U ∧ U.Nonempty)
    (E : EuclideanSpace ℝ (Fin (P * r)) → EuclideanSpace ℝ (Fin d))
    (hE : ContinuousOn E Ω)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (H_out : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin P))
    (hrep : ∀ x ∈ Ω, ∀ n : ℕ,
      parentAvg P r ((upwindOp (P * r) lam ^ n) x) = H_out ((F^[n]) (E x))) :
    Module.finrank ℝ (LinearMap.range (obsMap P r (r - 1) lam)) ≤ d ∧
      (obsMatrix P r (r - 1) lam).rank = P * r - r + 1 ∧
      P * r - r + 1 ≤ d := by
  let G : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin (((r - 1) + 1) * P)) := fun p ↦
    WithLp.toLp 2 fun row : Fin (((r - 1) + 1) * P) ↦
      let b := finProdFinEquiv.symm row
      (H_out ((F^[b.1.1]) p.2)).ofLp b.2
  have hfac : ∀ x ∈ Ω, obsMap P r (r - 1) lam x =
      G ((0 : EuclideanSpace ℝ (Fin (P * r)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 0)) x, E x) := by
    intro x hx
    ext row
    rcases finProdFinEquiv.surjective row with ⟨⟨t, K⟩, rfl⟩
    rw [obsMap_apply, hrep x hx t.1]
    dsimp [G]
    rw [Equiv.symm_apply_apply]
  have hle := continuousEncoder_rank_le (obsMap P r (r - 1) lam)
    (0 : EuclideanSpace ℝ (Fin (P * r)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 0)) hΩ E hE G hfac
  have hC0 : Module.finrank ℝ
      (LinearMap.range (0 : EuclideanSpace ℝ (Fin (P * r)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 0))) =
      0 := by
    rw [LinearMap.range_zero, finrank_bot]
  rw [hC0, zero_add] at hle
  have hrank_obs : (obsMatrix P r (r - 1) lam).rank = P * r - r + 1 := by
    rw [obsMatrix_rank P r (r - 1) lam hP hr hlam₀, min_self, mul_comm (P - 1) (r - 1),
      satState_dim_eq P r]
  have hfin_obs : Module.finrank ℝ (LinearMap.range (obsMap P r (r - 1) lam)) =
      P * r - r + 1 := by
    rw [finrank_range_obsMap P r (r - 1) lam hP hr hlam₀, min_self, mul_comm (P - 1) (r - 1),
      satState_dim_eq P r]
  exact ⟨hle, hrank_obs, hfin_obs ▸ hle⟩

/-- Sharpness of the minimal autonomous dimension:
the saturated predictive state `(satState P r lam 0, F, satStateOutput P r)` from
`autonomous_satState_update` has exact dimension `P + (r - 1) * (P - 1) = P * r - r + 1` and
reproduces all future parent averages. -/
theorem autonomous_satState_attains_minimal_dimension (P r : ℕ) [NeZero P] [NeZero r]
    (hr : 2 ≤ r) (lam : ℝ) :
    P + (r - 1) * (P - 1) = P * r - r + 1 ∧
      ∃ F : EuclideanSpace ℝ (Fin (P + (r - 1) * (P - 1))) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (P + (r - 1) * (P - 1))),
        Continuous (satState P r lam 0) ∧
          (∀ n (x : EuclideanSpace ℝ (Fin (P * r))),
            satState P r lam (n + 1) x = F (satState P r lam n x)) ∧
          (∀ (x : EuclideanSpace ℝ (Fin (P * r))) (n : ℕ),
            parentAvg P r ((upwindOp (P * r) lam ^ n) x) =
              satStateOutput P r ((F^[n]) (satState P r lam 0 x))) := by
  obtain ⟨F, hstep, hroll⟩ := autonomous_satState_update P r hr lam
  refine ⟨satState_dim_eq P r, F,
    LinearMap.continuous_of_finiteDimensional (satState P r lam 0), hstep, fun x n ↦ ?_⟩
  rw [← linearMap_pow_apply_eq_iterate F n (satState P r lam 0 x)]
  exact hroll n x

end MinimalAutonomousDimension

end Papers.arxiv_2608_08633
