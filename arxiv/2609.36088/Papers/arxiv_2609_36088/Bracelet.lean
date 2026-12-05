module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "Resultants, Recursive Formulas and Binet Formulas for $\textrm{SU}(N)$ Verlinde
   Sums", arXiv:2609.36088, https://arxiv.org/abs/2609.36088. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36088.Defs
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Burnside's Lemma and Binary Bracelet Counts

This module formalizes Section 2.4 and the Appendix of Jorgenson, Karlsson, and Smajlović,
*Resultants, Recursive Formulas and Binet Formulas for $\mathrm{SU}(N)$ Verlinde Sums*
(`arXiv:2609.36088`, `v1`), verified under standard Lean axioms.

We define the dihedral action of $D_m$ (`DihedralGroup m`) on $\mathbb{Z}/m\mathbb{Z}$ and
$N$-element subsets, the binary bracelet orbit count $B(N, m)$ (`braceletCount`), the subset
Vandermonde invariant $\rho(T)$ (`subsetRho`), prove the Burnside rotation and reflection
fixed-point formulas following the Appendix, and prove equivalence with Gupta's totient formula.

## Main declarations

* `Papers.«arxiv-2609.36088».dihedralActZMod`, `instMulActionDihedralZMod`,
  `instMulActionDihedralSubsets`: scoped actions of `DihedralGroup m` on `ZMod m` and $N$-subsets.
* `Papers.«arxiv-2609.36088».braceletCount`: binary bracelet orbit count $B(N, m)$.
* `Papers.«arxiv-2609.36088».zmodCircle`, `subsetRho`, `subsetRho_eq_of_equiv`: $m$-th roots of
  unity indexed by `ZMod m` and squared Vandermonde modulus $\rho(T)$.
* `Papers.«arxiv-2609.36088».braceletRotationSum`, `braceletReflectionSum`,
  `guptaRotationSum`, `guptaReflectionSum`: Burnside and Gupta closed-form terms.
* `Papers.«arxiv-2609.36088».sum_card_fixedBy_rotation`, `sum_card_fixedBy_reflection`: Burnside
  fixed-point sums over rotations and reflections of $D_m$.
* `Papers.«arxiv-2609.36088».two_mul_braceletCount`, `braceletCount_eq_burnside`,
  `braceletCount_eq_burnside_real`: Proposition `prop:bracelet` (`eq:Burnside_count`).
* `Papers.«arxiv-2609.36088».braceletRotationSum_eq_gupta`, `braceletReflectionSum_eq_gupta`,
  `braceletCount_eq_gupta`, `braceletCount_eq_gupta_real`: Gupta's formula (`eq:second`, `eq:R2`).

## Source correspondence

* `JKS_SUN_26Sep_AK.tex`, Section 2.4 (`prop:bracelet`, `eq:Burnside_count`, `eq:second`, `eq:R2`,
  lines 375–449) and Appendix (`Proof of Proposition prop:bracelet`, lines 1702–1782)
  (`arXiv:2609.36088`).
-/

public section

namespace Papers.arxiv_2609_36088

/-! ### Dihedral group action on `ZMod m`, bracelet count, and `subsetRho` -/

/-- Left action of $D_m$ on $\mathbb{Z}/m\mathbb{Z}$: rotations act by $r_i \cdot x = x - i$
and reflections by $sr_j \cdot x = j - x$. -/
def dihedralActZMod {m : ℕ} : DihedralGroup m → ZMod m → ZMod m
  | DihedralGroup.r i => fun x ↦ x - i
  | DihedralGroup.sr j => fun x ↦ j - x

/-- Scoped left `MulAction` of `DihedralGroup m` on `ZMod m`. -/
scoped instance instMulActionDihedralZMod (m : ℕ) : MulAction (DihedralGroup m) (ZMod m) where
  smul := dihedralActZMod
  one_smul x := by
    change dihedralActZMod (DihedralGroup.r 0) x = x; simp [dihedralActZMod]
  mul_smul g₁ g₂ x := by
    rcases g₁ with i | i <;> rcases g₂ with j | j <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, HSMul.hSMul, SMul.smul, dihedralActZMod] <;> ring

@[simp]
theorem dihedral_r_smul_zmod {m : ℕ} (i x : ZMod m) : (DihedralGroup.r i) • x = x - i := by rfl

@[simp]
theorem dihedral_sr_smul_zmod {m : ℕ} (j x : ZMod m) : (DihedralGroup.sr j) • x = j - x := by rfl

/-- Scoped left `MulAction` of `DihedralGroup m` on $N$-element subsets of `ZMod m`. -/
scoped instance instMulActionDihedralSubsets (m N : ℕ) :
    MulAction (DihedralGroup m) {T : Finset (ZMod m) // T.card = N} where
  smul g T :=
    ⟨T.1.image (g • ·), by rw [Finset.card_image_of_injective _ (MulAction.injective g), T.2]⟩
  one_smul T := by
    ext x; change x ∈ T.1.image ((1 : DihedralGroup m) • ·) ↔ x ∈ T.1
    simp only [Finset.mem_image, one_smul, exists_eq_right]
  mul_smul g₁ g₂ T := by
    ext x; change x ∈ T.1.image ((g₁ * g₂) • ·) ↔ x ∈ (T.1.image (g₂ • ·)).image (g₁ • ·)
    simp only [Finset.mem_image, mul_smul]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨g₂ • a, ⟨a, ha, rfl⟩, h⟩, fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩⟩

@[simp]
theorem coe_dihedral_smul_subset {m N : ℕ} (g : DihedralGroup m)
    (T : {T : Finset (ZMod m) // T.card = N}) :
    ((g • T : {T : Finset (ZMod m) // T.card = N}) : Finset (ZMod m)) =
      (T : Finset (ZMod m)).image (g • ·) := by rfl

/-- Scoped decidability of fixed-point membership for the dihedral action on $N$-subsets. -/
scoped instance instDecidablePredMemFixedBySubsets {m N : ℕ} (g : DihedralGroup m) :
    DecidablePred (· ∈ MulAction.fixedBy {T : Finset (ZMod m) // T.card = N} g) :=
  fun T ↦ inferInstanceAs (Decidable (g • T = T))

/-- The binary bracelet count $B(N, m)$: number of $D_m$-orbits of $N$-subsets of
$\mathbb{Z}/m\mathbb{Z}$. -/
noncomputable def braceletCount (N m : ℕ) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (DihedralGroup m) {T : Finset (ZMod m) // T.card = N})

theorem braceletCount_def (N m : ℕ) :
    braceletCount N m =
      Nat.card (MulAction.orbitRel.Quotient (DihedralGroup m)
        {T : Finset (ZMod m) // T.card = N}) := by rfl

/-- Mapping a residue class $t \in \mathbb{Z}/m\mathbb{Z}$ to $e^{2\pi i t / m}$. -/
noncomputable def zmodCircle (m : ℕ) (t : ZMod m) : ℂ := circleRoot m (t.val : ℤ)

theorem zmodCircle_def (m : ℕ) (t : ZMod m) :
    zmodCircle m t = circleRoot m (t.val : ℤ) := by rfl

/-- Squared Vandermonde modulus $\rho(T) = |\Delta(e^{2\pi i t / m} : t \in T)|^2$. -/
noncomputable def subsetRho {m : ℕ} (T : Finset (ZMod m)) : ℝ :=
  Complex.normSq
    (vandermondeProd (fun i : Fin T.card ↦ zmodCircle m (T.equivFin.symm i)))

theorem subsetRho_def {m : ℕ} (T : Finset (ZMod m)) :
    subsetRho T = Complex.normSq
      (vandermondeProd (fun i : Fin T.card ↦ zmodCircle m (T.equivFin.symm i))) := by rfl

/-- `subsetRho T` can be evaluated along any bijection `Fin n ≃ T`. -/
theorem subsetRho_eq_of_equiv {m n : ℕ} (T : Finset (ZMod m)) (e : Fin n ≃ T) :
    subsetRho T = Complex.normSq (vandermondeProd (fun i : Fin n ↦ zmodCircle m (e i))) := by
  have hn : T.card = n := by simpa using Fintype.card_congr (T.equivFin.symm.trans e.symm)
  subst hn; let σ : Equiv.Perm (Fin T.card) := e.trans T.equivFin
  have hcomp : (fun i : Fin T.card ↦ zmodCircle m (e i)) =
      (fun i : Fin T.card ↦ zmodCircle m (T.equivFin.symm i)) ∘ σ := by funext i; simp [σ]
  rw [hcomp, normSq_vandermondeProd_comp_perm, subsetRho_def]

/-! ### Closed-form rotation and reflection terms (Burnside and Gupta forms) -/

/-- The rotation contribution $\sum_{k=0}^{m-1} \binom{d_k}{N d_k / m} \mathbf{1}_{m/d_k \mid N}$
with $d_k = \gcd(m, k)$ in Proposition `prop:bracelet`. -/
def braceletRotationSum (N m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m,
    if (m / Nat.gcd m k) ∣ N then (Nat.gcd m k).choose (N * Nat.gcd m k / m) else 0

theorem braceletRotationSum_def (N m : ℕ) :
    braceletRotationSum N m = ∑ k ∈ Finset.range m,
      if (m / Nat.gcd m k) ∣ N then (Nat.gcd m k).choose (N * Nat.gcd m k / m) else 0 := by rfl

/-- The reflection contribution $R(N, m)$ in Proposition `prop:bracelet`. -/
def braceletReflectionSum (N m : ℕ) : ℕ :=
  if Odd m then m * ((m - 1) / 2).choose (N / 2)
  else (m / 2) * (∑ f ∈ Finset.range 3,
      if f ≤ N ∧ 2 ∣ (N - f) then (Nat.choose 2 f) * ((m - 2) / 2).choose ((N - f) / 2) else 0) +
    (m / 2) * (if 2 ∣ N then (m / 2).choose (N / 2) else 0)

theorem braceletReflectionSum_def (N m : ℕ) :
    braceletReflectionSum N m = if Odd m then m * ((m - 1) / 2).choose (N / 2)
      else (m / 2) * (∑ f ∈ Finset.range 3, if f ≤ N ∧ 2 ∣ (N - f) then
          (Nat.choose 2 f) * ((m - 2) / 2).choose ((N - f) / 2) else 0) +
        (m / 2) * (if 2 ∣ N then (m / 2).choose (N / 2) else 0) := by rfl

/-- Gupta's totient rotation sum $\sum_{q \mid \gcd(m, N)} \varphi(q) \binom{m/q}{N/q}$
(`eq:second`). -/
def guptaRotationSum (N m : ℕ) : ℕ :=
  ∑ q ∈ (Nat.gcd m N).divisors, Nat.totient q * (m / q).choose (N / q)

theorem guptaRotationSum_def (N m : ℕ) :
    guptaRotationSum N m =
      ∑ q ∈ (Nat.gcd m N).divisors, Nat.totient q * (m / q).choose (N / q) := by rfl

/-- Gupta's simplified reflection term $R_2(N, m)$ (`eq:R2`). -/
def guptaReflectionSum (N m : ℕ) : ℕ :=
  if Odd m then m * ((m - 1) / 2).choose (N / 2)
  else if Even N then m * (m / 2).choose (N / 2)
  else m * ((m - 2) / 2).choose ((N - 1) / 2)

theorem guptaReflectionSum_def (N m : ℕ) :
    guptaReflectionSum N m = if Odd m then m * ((m - 1) / 2).choose (N / 2)
      else if Even N then m * (m / 2).choose (N / 2)
      else m * ((m - 2) / 2).choose ((N - 1) / 2) := by rfl

/-! ### Rotation fixed points (Appendix, lines 1710–1734) -/

private lemma castHom_gcd_apply_self {m : ℕ} [NeZero m] (i : ZMod m) :
    ZMod.castHom (Nat.gcd_dvd_left m i.val) (ZMod (Nat.gcd m i.val)) i = 0 := by
  have h := map_natCast (ZMod.castHom (Nat.gcd_dvd_left m i.val) (ZMod (Nat.gcd m i.val))) i.val
  rw [ZMod.natCast_zmod_val i] at h; rw [h, ZMod.natCast_eq_zero_iff]
  exact Nat.gcd_dvd_right m i.val

private lemma exists_nat_mul_sub_of_castHom_eq {m : ℕ} [NeZero m] (i x y : ZMod m)
    (hxy : ZMod.castHom (Nat.gcd_dvd_left m i.val) (ZMod (Nat.gcd m i.val)) x =
      ZMod.castHom (Nat.gcd_dvd_left m i.val) (ZMod (Nat.gcd m i.val)) y) :
    ∃ n : ℕ, x = y - (n : ZMod m) * i := by
  set d := Nat.gcd m i.val
  let π : ZMod m →+* ZMod d := ZMod.castHom (Nat.gcd_dvd_left m i.val) (ZMod d)
  let z : ZMod m := y - x
  have hz0 : π z = 0 := by dsimp only [z]; rw [map_sub, hxy, sub_self]
  have hzc : ((z.val : ℕ) : ZMod d) = 0 := by
    rw [← map_natCast π z.val, ZMod.natCast_zmod_val]; exact hz0
  obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff z.val d).mp hzc
  have hd_mod : (d : ZMod m) = (Nat.gcdB m i.val : ZMod m) * i := by
    have hcast := congrArg (Int.cast : ℤ → ZMod m) (Nat.gcd_eq_gcd_ab m i.val)
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul,
      zero_add, ZMod.natCast_zmod_val] at hcast
    rw [mul_comm] at hcast; exact hcast
  let a : ℤ := (t : ℤ) * Nat.gcdB m i.val
  have hz_eq : z = (a : ZMod m) * i := by
    rw [← ZMod.natCast_zmod_val z, ht]; push_cast; rw [hd_mod]
    simp only [a, Int.cast_mul, Int.cast_natCast]; ring
  exact ⟨(a : ZMod m).val, by rw [ZMod.natCast_zmod_val, ← hz_eq]; dsimp only [z]; ring⟩

private lemma rotation_image_eq_iff_fiber_closed {m : ℕ} [NeZero m] (i : ZMod m)
    (T : Finset (ZMod m)) :
    T.image (fun x ↦ x - i) = T ↔
      ∀ x y : ZMod m, y ∈ T →
        ZMod.castHom (Nat.gcd_dvd_left m i.val) (ZMod (Nat.gcd m i.val)) x =
          ZMod.castHom (Nat.gcd_dvd_left m i.val) (ZMod (Nat.gcd m i.val)) y → x ∈ T := by
  let π := ZMod.castHom (Nat.gcd_dvd_left m i.val) (ZMod (Nat.gcd m i.val))
  have hpi : π i = 0 := castHom_gcd_apply_self i
  constructor
  · intro hT x y hy hxy
    have hiter : ∀ n : ℕ, y - (n : ZMod m) * i ∈ T := fun n ↦ by
      induction n with
      | zero => simpa using hy
      | succ n ih =>
        have hstep : y - ((n + 1 : ℕ) : ZMod m) * i = (y - (n : ZMod m) * i) - i := by
          push_cast; ring
        rw [hstep, ← hT]; exact Finset.mem_image_of_mem _ ih
    obtain ⟨n, rfl⟩ := exists_nat_mul_sub_of_castHom_eq i x y hxy; exact hiter n
  · intro hclosed; ext z; simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hclosed (y - i) y hy (by change π (y - i) = π y; rw [map_sub, hpi, sub_zero])
    · intro hz; refine ⟨z + i, hclosed (z + i) z hz ?_, by ring⟩
      change π (z + i) = π z; rw [map_add, hpi, add_zero]

private lemma card_castHom_fiber {m d : ℕ} [NeZero m] (hd : d ∣ m) (r : ZMod d) :
    ((Finset.univ : Finset (ZMod m)).filter
      (fun x ↦ ZMod.castHom hd (ZMod d) x = r)).card = m / d := by
  have hm : 1 ≤ m := NeZero.one_le; have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  have hd_nz : NeZero d := ⟨by omega⟩
  let π : ZMod m →+* ZMod d := ZMod.castHom hd (ZMod d)
  let fib : ZMod d → Finset (ZMod m) := fun s ↦ Finset.univ.filter (fun x ↦ π x = s)
  have hfib_eq : ∀ s : ZMod d, (fib s).card = (fib 0).card := fun s ↦ by
    have hs_cast : π (s.val : ZMod m) = s := by rw [map_natCast, ZMod.natCast_zmod_val]
    refine Finset.card_bij (fun x _ ↦ x - (s.val : ZMod m)) ?_
      (fun _ _ _ _ h ↦ sub_left_inj.mp h) ?_
    · intro x hx; simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [map_sub, hx, hs_cast, sub_self]
    · intro y hy; simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨y + (s.val : ZMod m), by
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, map_add, hy, hs_cast,
          zero_add], by ring⟩
  have hsum : m = d * (fib 0).card := by
    have huniv : (Finset.univ : Finset (ZMod m)).card = ∑ s : ZMod d, (fib s).card := by
      simpa [fib] using (Finset.card_eq_sum_card_fiberwise (f := π)
        (s := (Finset.univ : Finset (ZMod m))) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _))
    have hsum_d : (∑ s : ZMod d, (fib s).card) = d * (fib 0).card := by
      simp_rw [hfib_eq, Finset.sum_const, Finset.card_univ, ZMod.card d, smul_eq_mul]
    exact (ZMod.card m).symm.trans (huniv.trans hsum_d)
  change (fib r).card = m / d
  rw [hfib_eq r]; exact Nat.eq_div_of_mul_eq_right (by omega) hsum.symm

private lemma card_fixedBy_rotation {N m : ℕ} [NeZero m] (i : ZMod m) :
    Fintype.card (MulAction.fixedBy {T : Finset (ZMod m) // T.card = N} (DihedralGroup.r i)) =
      if (m / Nat.gcd m i.val) ∣ N then
        (Nat.gcd m i.val).choose (N * Nat.gcd m i.val / m)
      else 0 := by
  have hm : 1 ≤ m := NeZero.one_le; set d := Nat.gcd m i.val
  have hd_dvd : d ∣ m := Nat.gcd_dvd_left m i.val
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left i.val hm; have hd_nz : NeZero d := ⟨by omega⟩
  let π : ZMod m →+* ZMod d := ZMod.castHom hd_dvd (ZMod d)
  let pull : Finset (ZMod d) → Finset (ZMod m) := fun S ↦ Finset.univ.filter (fun x ↦ π x ∈ S)
  have hfib_card : ∀ r : ZMod d, (Finset.univ.filter (fun x ↦ π x = r)).card = m / d :=
    card_castHom_fiber hd_dvd
  have hpull_card : ∀ S : Finset (ZMod d), (pull S).card = S.card * (m / d) := fun S ↦ by
    rw [show pull S = S.biUnion (fun r ↦ Finset.univ.filter (fun x ↦ π x = r)) by
      ext x; simp [pull], Finset.card_biUnion]
    · simp_rw [hfib_card, Finset.sum_const, smul_eq_mul]
    · intro r₁ _ r₂ _ hne; refine Finset.disjoint_left.mpr fun x h1 h2 ↦ hne ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact h1.symm.trans h2
  have himg_pull : ∀ S : Finset (ZMod d), (pull S).image π = S := fun S ↦ by
    ext r; simp only [Finset.mem_image, pull, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun hr ↦ ⟨(r.val : ZMod m),
      by simpa only [map_natCast, ZMod.natCast_zmod_val] using hr,
      by rw [map_natCast, ZMod.natCast_zmod_val]⟩⟩
  have hfixed_iff : ∀ T : {T : Finset (ZMod m) // T.card = N},
      T ∈ MulAction.fixedBy {T : Finset (ZMod m) // T.card = N} (DihedralGroup.r i) ↔
        pull (T.1.image π) = T.1 := fun T ↦ by
    change DihedralGroup.r i • T = T ↔ pull (T.1.image π) = T.1
    rw [Subtype.ext_iff, coe_dihedral_smul_subset]
    simp only [dihedral_r_smul_zmod]; rw [rotation_image_eq_iff_fiber_closed]
    constructor
    · intro hclosed; ext x
      simp only [pull, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hclosed x y hy hyx.symm, fun hx ↦ ⟨x, hx, rfl⟩⟩
    · intro hpull x y hy hxy; rw [← hpull]
      simp only [pull, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨y, hy, hxy.symm⟩
  split_ifs with hdiv
  · obtain ⟨j, hj⟩ := hdiv
    have hNd : N * d / m = j := by
      have h1 : N * d = m * j := by rw [hj, mul_right_comm, Nat.div_mul_cancel hd_dvd]
      rw [h1, Nat.mul_div_cancel_left j hm]
    have hcard_iff : ∀ S : Finset (ZMod d),
        S.card * (m / d) = N ↔ S.card = N * d / m := fun S ↦ by
      have hq_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hd_dvd) hd_pos
      rw [hNd, hj, mul_comm (m / d) j, Nat.mul_left_inj (by omega)]
    let e : {S : Finset (ZMod d) // S.card = N * d / m} ≃
        MulAction.fixedBy {T : Finset (ZMod m) // T.card = N} (DihedralGroup.r i) :=
      { toFun := fun S ↦ ⟨⟨pull S.1, by rw [hpull_card, (hcard_iff S.1).mpr S.2]⟩,
          by rw [hfixed_iff]; dsimp only; rw [himg_pull]⟩
        invFun := fun T ↦ ⟨T.1.1.image π, by
          refine (hcard_iff _).mp ?_; rw [← hpull_card, (hfixed_iff T.1).mp T.2, T.1.2]⟩
        left_inv := fun S ↦ Subtype.ext (himg_pull S.1)
        right_inv := fun T ↦ Subtype.ext (Subtype.ext ((hfixed_iff T.1).mp T.2)) }
    rw [← Fintype.card_congr e, Fintype.card_finset_len, ZMod.card d]
  · have : IsEmpty
        (MulAction.fixedBy {T : Finset (ZMod m) // T.card = N} (DihedralGroup.r i)) := by
      refine ⟨fun T ↦ hdiv ⟨(T.1.1.image π).card, ?_⟩⟩
      rw [mul_comm, ← hpull_card, (hfixed_iff T.1).mp T.2, T.1.2]
    exact Fintype.card_eq_zero

/-- Sum of rotation fixed-point counts in $D_m$ acting on $N$-subsets of $\mathbb{Z}/m\mathbb{Z}$
(Appendix, lines 1710–1734). -/
theorem sum_card_fixedBy_rotation (N m : ℕ) [NeZero m] :
    (∑ i : ZMod m,
      Fintype.card (MulAction.fixedBy {T : Finset (ZMod m) // T.card = N} (DihedralGroup.r i))) =
      braceletRotationSum N m := by
  rw [braceletRotationSum_def]; simp_rw [card_fixedBy_rotation]
  refine Finset.sum_bij (fun i _ ↦ i.val) (fun i _ ↦ Finset.mem_range.mpr (ZMod.val_lt i))
    (fun _ _ _ _ h ↦ ZMod.val_injective m h) (fun k hk ↦ ⟨(k : ZMod m), Finset.mem_univ _,
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩) (fun _ _ ↦ rfl)

/-! ### Reflection fixed points (Appendix, lines 1737–1779) -/

private lemma reflection_image_eq_iff {m : ℕ} (c : ZMod m) (T : Finset (ZMod m)) :
    T.image (fun x ↦ c - x) = T ↔ ∀ x ∈ T, c - x ∈ T := by
  constructor
  · intro hT x hx; rw [← hT]; exact Finset.mem_image_of_mem _ hx
  · intro hclosed; ext y; simp only [Finset.mem_image]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hclosed x hx, fun hy ↦ ⟨c - y, hclosed y hy, by ring⟩⟩

private lemma card_fixedBy_reflection_of_fix {N m : ℕ} [NeZero m] (c : ZMod m) :
    let fixC := (Finset.univ : Finset (ZMod m)).filter (fun x ↦ c - x = x)
    Fintype.card (MulAction.fixedBy {T : Finset (ZMod m) // T.card = N} (DihedralGroup.sr c)) =
      ∑ f ∈ Finset.range (fixC.card + 1),
        if f ≤ N ∧ 2 ∣ (N - f) then
          fixC.card.choose f * ((m - fixC.card) / 2).choose ((N - f) / 2)
        else 0 := by
  intro fixC
  let pairC : Finset (ZMod m) := Finset.univ.filter (fun x ↦ x.val < (c - x).val)
  let pairImg : Finset (ZMod m) := pairC.image (fun x ↦ c - x)
  have hmem_pairImg : ∀ x : ZMod m, x ∈ pairImg ↔ (c - x).val < x.val := fun x ↦ by
    simp only [pairImg, Finset.mem_image, pairC, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ by simpa [sub_sub_cancel] using hy,
      fun hx ↦ ⟨c - x, by simpa [sub_sub_cancel] using hx, by ring⟩⟩
  have hmem_fixC : ∀ x : ZMod m, x ∈ fixC ↔ x.val = (c - x).val := fun x ↦ by
    simp only [fixC, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ congrArg ZMod.val h.symm, fun h ↦ (ZMod.val_injective m h).symm⟩
  have hdisj_fp : Disjoint fixC pairC := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    rw [hmem_fixC] at h1
    simp only [pairC, Finset.mem_filter, Finset.mem_univ, true_and] at h2; omega
  have hdisj_fi : Disjoint fixC pairImg := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    rw [hmem_fixC] at h1; rw [hmem_pairImg] at h2; omega
  have hdisj_pi : Disjoint pairC pairImg := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    simp only [pairC, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    rw [hmem_pairImg] at h2; omega
  have huniv_part : (Finset.univ : Finset (ZMod m)) = fixC ∪ (pairC ∪ pairImg) := by
    ext x; simp only [Finset.mem_univ, Finset.mem_union, hmem_fixC, hmem_pairImg, pairC,
      Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy x.val (c - x).val with h | h | h <;> [exact Or.inr (Or.inl h);
      exact Or.inl h; exact Or.inr (Or.inr h)]
  have refl_inj : Function.Injective (fun x : ZMod m ↦ c - x) := fun _ _ h ↦ by
    simpa using congrArg (fun z ↦ c - z) h
  have hpair_card : pairC.card = (m - fixC.card) / 2 := by
    have hm_eq : (Finset.univ : Finset (ZMod m)).card =
        fixC.card + (pairC.card + pairImg.card) := by
      rw [huniv_part,
        Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_fp, hdisj_fi⟩),
        Finset.card_union_of_disjoint hdisj_pi]
    rw [Finset.card_univ, ZMod.card m, Finset.card_image_of_injective _ refl_inj] at hm_eq; omega
  let validPairs : Finset (Finset (ZMod m) × Finset (ZMod m)) :=
    (fixC.powerset ×ˢ pairC.powerset).filter (fun AB ↦ AB.1.card + 2 * AB.2.card = N)
  let build : Finset (ZMod m) × Finset (ZMod m) → Finset (ZMod m) :=
    fun AB ↦ AB.1 ∪ (AB.2 ∪ AB.2.image (fun x ↦ c - x))
  have hbuild_card : ∀ AB ∈ fixC.powerset ×ˢ pairC.powerset,
      (build AB).card = AB.1.card + 2 * AB.2.card := by
    rintro ⟨A, B⟩ hAB; simp only [Finset.mem_product, Finset.mem_powerset] at hAB
    have hBi_sub : B.image (fun x ↦ c - x) ⊆ pairImg := Finset.image_subset_image hAB.2
    dsimp only [build]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
        ⟨Disjoint.mono hAB.1 hAB.2 hdisj_fp, Disjoint.mono hAB.1 hBi_sub hdisj_fi⟩),
      Finset.card_union_of_disjoint (Disjoint.mono hAB.2 hBi_sub hdisj_pi),
      Finset.card_image_of_injective _ refl_inj]; omega
  have hbuild_inv : ∀ AB ∈ fixC.powerset ×ˢ pairC.powerset,
      ∀ x ∈ build AB, c - x ∈ build AB := by
    rintro ⟨A, B⟩ hAB x hx; simp only [Finset.mem_product, Finset.mem_powerset] at hAB
    simp only [build, Finset.mem_union, Finset.mem_image] at hx ⊢
    rcases hx with hxA | hxB | ⟨y, hyB, rfl⟩
    · have hfix := (Finset.mem_filter.mp (hAB.1 hxA)).2; left; rwa [hfix]
    · exact Or.inr (Or.inr ⟨x, hxB, rfl⟩)
    · exact Or.inr (Or.inl (by simpa [sub_sub_cancel] using hyB))
  have hrecover : ∀ AB ∈ fixC.powerset ×ˢ pairC.powerset,
      build AB ∩ fixC = AB.1 ∧ build AB ∩ pairC = AB.2 := by
    rintro ⟨A, B⟩ hAB; simp only [Finset.mem_product, Finset.mem_powerset] at hAB
    have hBi : B.image (fun x ↦ c - x) ⊆ pairImg := Finset.image_subset_image hAB.2
    constructor <;> ext x <;> simp only [build, Finset.mem_inter, Finset.mem_union]
    · exact ⟨fun ⟨hx, hxf⟩ ↦ hx.elim id (fun h ↦ h.elim
        (fun hxB ↦ (Finset.disjoint_left.mp hdisj_fp hxf (hAB.2 hxB)).elim)
        (fun hxBi ↦ (Finset.disjoint_left.mp hdisj_fi hxf (hBi hxBi)).elim)),
        fun hxA ↦ ⟨Or.inl hxA, hAB.1 hxA⟩⟩
    · exact ⟨fun ⟨hx, hxp⟩ ↦ hx.elim
        (fun hxA ↦ (Finset.disjoint_left.mp hdisj_fp (hAB.1 hxA) hxp).elim)
        (fun h ↦ h.elim id (fun hxBi ↦ (Finset.disjoint_left.mp hdisj_pi hxp (hBi hxBi)).elim)),
        fun hxB ↦ ⟨Or.inr (Or.inl hxB), hAB.2 hxB⟩⟩
  have hsplit_inv : ∀ T : Finset (ZMod m), (∀ x ∈ T, c - x ∈ T) →
      build (T ∩ fixC, T ∩ pairC) = T := fun T hT ↦ by
    ext x; simp only [build, Finset.mem_union, Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro (⟨hxT, _⟩ | ⟨hxT, _⟩ | ⟨y, ⟨hyT, _⟩, rfl⟩) <;> [exact hxT; exact hxT; exact hT y hyT]
    · intro hxT; rcases lt_trichotomy x.val (c - x).val with hlt | heq | hgt
      · exact Or.inr (Or.inl ⟨hxT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩)
      · exact Or.inl ⟨hxT, (hmem_fixC x).mpr heq⟩
      · exact Or.inr (Or.inr ⟨c - x, ⟨hT x hxT, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa [sub_sub_cancel] using hgt⟩⟩, by ring⟩)
  have hfixed_iff : ∀ T : {T : Finset (ZMod m) // T.card = N},
      T ∈ MulAction.fixedBy {T : Finset (ZMod m) // T.card = N} (DihedralGroup.sr c) ↔
        ∀ x ∈ T.1, c - x ∈ T.1 := fun T ↦ by
    change DihedralGroup.sr c • T = T ↔ ∀ x ∈ T.1, c - x ∈ T.1
    rw [Subtype.ext_iff, coe_dihedral_smul_subset]
    simp only [dihedral_sr_smul_zmod]; exact reflection_image_eq_iff c T.1
  let e : validPairs ≃
      MulAction.fixedBy {T : Finset (ZMod m) // T.card = N} (DihedralGroup.sr c) :=
    { toFun := fun AB ↦ ⟨⟨build AB.1, by
          have hm := Finset.mem_filter.mp AB.2; rw [hbuild_card AB.1 hm.1, hm.2]⟩,
          (hfixed_iff _).mpr (hbuild_inv AB.1 (Finset.mem_filter.mp AB.2).1)⟩
      invFun := fun T ↦ ⟨(T.1.1 ∩ fixC, T.1.1 ∩ pairC), by
        have hsub : (T.1.1 ∩ fixC, T.1.1 ∩ pairC) ∈ fixC.powerset ×ˢ pairC.powerset :=
          Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
            Finset.mem_powerset.mpr Finset.inter_subset_right⟩
        refine Finset.mem_filter.mpr ⟨hsub, ?_⟩
        rw [← hbuild_card _ hsub, hsplit_inv T.1.1 ((hfixed_iff T.1).mp T.2), T.1.2]⟩
      left_inv := fun AB ↦ by
        have hrec := hrecover AB.1 (Finset.mem_filter.mp AB.2).1
        exact Subtype.ext (Prod.ext hrec.1 hrec.2)
      right_inv := fun T ↦ Subtype.ext (Subtype.ext
        (hsplit_inv T.1.1 ((hfixed_iff T.1).mp T.2))) }
  rw [← Fintype.card_congr e, Fintype.card_coe, ← hpair_card]
  rw [show validPairs.card = ∑ A ∈ fixC.powerset,
      (pairC.powerset.filter (fun B ↦ A.card + 2 * B.card = N)).card by
    simp only [validPairs, Finset.card_filter, Finset.sum_product]]
  have hinner : ∀ A : Finset (ZMod m),
      (pairC.powerset.filter (fun B ↦ A.card + 2 * B.card = N)).card =
        if A.card ≤ N ∧ 2 ∣ (N - A.card) then pairC.card.choose ((N - A.card) / 2) else 0 := by
    intro A; split_ifs with hcond
    · rw [← Finset.card_powersetCard]; congr 1; ext B
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      exact ⟨fun ⟨hB, hEq⟩ ↦ ⟨hB, by omega⟩, fun ⟨hB, hEq⟩ ↦ ⟨hB, by omega⟩⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro B _ hEq; exact hcond ⟨by omega, ⟨B.card, by omega⟩⟩
  simp_rw [hinner]
  have hmaps : ∀ A ∈ fixC.powerset, A.card ∈ Finset.range (fixC.card + 1) := fun A hA ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hA)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [show fixC.powerset.filter (fun A ↦ A.card = f) = fixC.powersetCard f by
    ext A; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard],
    Finset.sum_congr rfl (fun A hA ↦ by rw [(Finset.mem_powersetCard.mp hA).2]),
    Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  split_ifs <;> simp

private lemma reflection_fix_eq_iff_val {m : ℕ} [NeZero m] (c x : ZMod m) :
    c - x = x ↔ 2 * x.val = c.val ∨ 2 * x.val = c.val + m := by
  have hm : 1 ≤ m := NeZero.one_le; have hx_lt : x.val < m := ZMod.val_lt x
  have heq_iff : c - x = x ↔ ((2 * x.val : ℕ) : ZMod m) = c := by
    have h2x : ((2 * x.val : ℕ) : ZMod m) = x + x := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [h2x]; exact ⟨fun h ↦ (eq_add_of_sub_eq h).symm, fun h ↦ sub_eq_of_eq_add h.symm⟩
  rw [heq_iff]; constructor
  · intro h; have hval := congrArg ZMod.val h; rw [ZMod.val_natCast] at hval
    have hdiv := Nat.div_add_mod (2 * x.val) m
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
        (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega : 2 * x.val < m * 2))) with h0 | h1
    · left; rw [h0, mul_zero, zero_add] at hdiv; omega
    · right; rw [h1, mul_one] at hdiv; omega
  · rintro (h | h) <;> [rw [h, ZMod.natCast_zmod_val];
      rw [h, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]]

private lemma card_reflection_fix_odd {m : ℕ} [NeZero m] (hodd : Odd m) (c : ZMod m) :
    ((Finset.univ : Finset (ZMod m)).filter (fun x ↦ c - x = x)).card = 1 := by
  have hc_lt : c.val < m := ZMod.val_lt c; obtain ⟨k, hk⟩ := hodd
  let v0 : ℕ := if Even c.val then c.val / 2 else (c.val + m) / 2
  have hv0_lt : v0 < m := by dsimp only [v0]; split_ifs <;> omega
  have hsingleton : (Finset.univ : Finset (ZMod m)).filter (fun x ↦ c - x = x) =
      {(v0 : ZMod m)} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      reflection_fix_eq_iff_val]
    have hx_lt : x.val < m := ZMod.val_lt x
    have hv0_val : ((v0 : ZMod m)).val = v0 := ZMod.val_natCast_of_lt hv0_lt
    constructor
    · intro hx; apply ZMod.val_injective m; rw [hv0_val]; dsimp only [v0]
      split_ifs with hc_ev
      · obtain ⟨r, hr⟩ := hc_ev; omega
      · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hc_ev; omega
    · intro hx; subst hx; rw [hv0_val]; dsimp only [v0]
      split_ifs with hc_ev
      · obtain ⟨r, hr⟩ := hc_ev; omega
      · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hc_ev; omega
  rw [hsingleton, Finset.card_singleton]

private lemma card_reflection_fix_even_even {m : ℕ} [NeZero m] (heven : Even m) (c : ZMod m)
    (hc : Even c.val) :
    ((Finset.univ : Finset (ZMod m)).filter (fun x ↦ c - x = x)).card = 2 := by
  have hc_lt : c.val < m := ZMod.val_lt c
  obtain ⟨k, hk⟩ := heven; obtain ⟨r, hr⟩ := hc
  let x₁ : ZMod m := (r : ZMod m); let x₂ : ZMod m := ((r + k : ℕ) : ZMod m)
  have hx₁_val : x₁.val = r := ZMod.val_natCast_of_lt (by omega)
  have hx₂_val : x₂.val = r + k := ZMod.val_natCast_of_lt (by omega)
  have hne : x₁ ≠ x₂ := fun h ↦ by have := congrArg ZMod.val h; omega
  have hpair : (Finset.univ : Finset (ZMod m)).filter (fun x ↦ c - x = x) = {x₁, x₂} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, reflection_fix_eq_iff_val]
    have hx_lt : x.val < m := ZMod.val_lt x
    constructor
    · rintro (h1 | h2) <;> [left; right] <;> (apply ZMod.val_injective m; omega)
    · rintro (rfl | rfl) <;> [left; right] <;> omega
  rw [hpair, Finset.card_pair hne]

private lemma card_reflection_fix_even_odd {m : ℕ} [NeZero m] (heven : Even m) (c : ZMod m)
    (hc : ¬ Even c.val) :
    ((Finset.univ : Finset (ZMod m)).filter (fun x ↦ c - x = x)).card = 0 := by
  obtain ⟨k, hk⟩ := heven; obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hc
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _; rw [reflection_fix_eq_iff_val]; omega

/-- Sum of reflection fixed-point counts in $D_m$ acting on $N$-subsets
(Appendix, lines 1737–1779). -/
theorem sum_card_fixedBy_reflection (N m : ℕ) [NeZero m] :
    (∑ c : ZMod m,
      Fintype.card (MulAction.fixedBy {T : Finset (ZMod m) // T.card = N}
        (DihedralGroup.sr c))) = braceletReflectionSum N m := by
  rw [braceletReflectionSum_def]
  by_cases hodd : Odd m
  · simp only [hodd, ↓reduceIte]
    have hterm : ∀ c : ZMod m, Fintype.card
        (MulAction.fixedBy {T : Finset (ZMod m) // T.card = N} (DihedralGroup.sr c)) =
        ((m - 1) / 2).choose (N / 2) := fun c ↦ by
      rw [card_fixedBy_reflection_of_fix c, card_reflection_fix_odd hodd c,
        Finset.sum_range_succ, Finset.sum_range_one]
      rcases Nat.even_or_odd N with ⟨s, _⟩ | ⟨s, _⟩
      · have h2 : 2 ∣ N := ⟨s, by omega⟩
        have h1 : ¬ (1 ≤ N ∧ 2 ∣ (N - 1)) := fun ⟨_, ⟨t, ht⟩⟩ ↦ by omega
        simp [h2, h1]
      · have h2 : ¬ 2 ∣ N := fun ⟨t, ht⟩ ↦ by omega
        have h1 : 1 ≤ N ∧ 2 ∣ (N - 1) := ⟨by omega, ⟨s, by omega⟩⟩
        have hd : (N - 1) / 2 = N / 2 := by omega
        simp [h2, h1, hd]
    simp [hterm, ZMod.card m]
  · simp only [hodd, ↓reduceIte]
    have heven : Even m := Nat.not_odd_iff_even.mp hodd
    let evSet : Finset (ZMod m) := Finset.univ.filter (fun c ↦ Even c.val)
    let odSet : Finset (ZMod m) := Finset.univ.filter (fun c ↦ ¬ Even c.val)
    obtain ⟨k, hk⟩ := heven; have hm_half : m / 2 = k := by omega
    have hev_card : evSet.card = m / 2 := by
      rw [hm_half, ← Finset.card_range k]
      refine (Finset.card_bij (fun j _ ↦ ((2 * j : ℕ) : ZMod m))
        (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun c hc ↦ ?_)).symm
      · have hj_lt := Finset.mem_range.mp hj
        simp only [evSet, Finset.mem_filter, Finset.mem_univ, true_and,
          ZMod.val_natCast_of_lt (by omega : 2 * j < m)]
        exact ⟨j, by omega⟩
      · rw [Finset.mem_range] at hj₁ hj₂
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
      · simp only [evSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        obtain ⟨j, hj⟩ := hc; have hc_lt := ZMod.val_lt c
        refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
        rw [show (2 * j : ℕ) = c.val by omega, ZMod.natCast_zmod_val]
    have hod_card : odSet.card = m / 2 := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (ZMod m))) (p := fun c : ZMod m ↦ Even c.val)
      rw [Finset.card_univ, ZMod.card m] at htot
      change evSet.card + odSet.card = m at htot; omega
    have hev_sum : (∑ c ∈ evSet, Fintype.card
        (MulAction.fixedBy {T : Finset (ZMod m) // T.card = N} (DihedralGroup.sr c))) =
        (m / 2) * ∑ f ∈ Finset.range 3,
          if f ≤ N ∧ 2 ∣ (N - f) then
            (Nat.choose 2 f) * ((m - 2) / 2).choose ((N - f) / 2)
          else 0 := by
      rw [Finset.sum_congr rfl fun c hc ↦ by
        simp only [evSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rw [card_fixedBy_reflection_of_fix c, card_reflection_fix_even_even ⟨k, hk⟩ c hc],
        Finset.sum_const, hev_card, smul_eq_mul]
    have hod_sum : (∑ c ∈ odSet, Fintype.card
        (MulAction.fixedBy {T : Finset (ZMod m) // T.card = N} (DihedralGroup.sr c))) =
        (m / 2) * (if 2 ∣ N then (m / 2).choose (N / 2) else 0) := by
      have hcongr : ∀ c ∈ odSet, Fintype.card
          (MulAction.fixedBy {T : Finset (ZMod m) // T.card = N} (DihedralGroup.sr c)) =
          if 2 ∣ N then (m / 2).choose (N / 2) else 0 := fun c hc ↦ by
        simp only [odSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rw [card_fixedBy_reflection_of_fix c, card_reflection_fix_even_odd ⟨k, hk⟩ c hc]; simp
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hod_card, smul_eq_mul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : ZMod m ↦ Even c.val),
      hev_sum, hod_sum]

/-! ### Main Burnside and Gupta bracelet count formulas (Section 2.4, `prop:bracelet`) -/

/-- Natural-number form of Burnside's bracelet count:
$2 m B(N, m) = \text{rotation sum} + \text{reflection sum}$ for all $m \ge 1$ and $N$. -/
theorem two_mul_braceletCount {N m : ℕ} (hm : 1 ≤ m) :
    2 * m * braceletCount N m = braceletRotationSum N m + braceletReflectionSum N m := by
  have hm_nz : NeZero m := ⟨by omega⟩
  let X := {T : Finset (ZMod m) // T.card = N}
  let Ω := MulAction.orbitRel.Quotient (DihedralGroup m) X
  let _instFinΩ : Fintype Ω := Fintype.ofFinite Ω
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (G := DihedralGroup m) (X := X)
  have hcardΩ : Fintype.card Ω = braceletCount N m := (Nat.card_eq_fintype_card (α := Ω)).symm
  rw [hcardΩ, DihedralGroup.card, mul_comm (braceletCount N m) (2 * m)] at hburn
  have hsum_split : (∑ g : DihedralGroup m, Fintype.card (MulAction.fixedBy X g)) =
      (∑ i : ZMod m, Fintype.card (MulAction.fixedBy X (DihedralGroup.r i))) +
      (∑ c : ZMod m, Fintype.card (MulAction.fixedBy X (DihedralGroup.sr c))) := by
    rw [← Fintype.sum_equiv DihedralGroup.equivSum.symm _
      (fun g ↦ Fintype.card (MulAction.fixedBy X g)) (fun _ ↦ rfl)]
    simp [Fintype.sum_sum_type]
  rw [← hburn, hsum_split, sum_card_fixedBy_rotation N m, sum_card_fixedBy_reflection N m]

/-- **Proposition `prop:bracelet` (`eq:Burnside_count`, rational form)**: closed-form Burnside
count of binary bracelets $B(N, m)$ over $\mathbb{Q}$. -/
theorem braceletCount_eq_burnside {N m : ℕ} (hm : 1 ≤ m) :
    (braceletCount N m : ℚ) = (1 / (2 * (m : ℚ))) *
      ((braceletRotationSum N m : ℚ) + (braceletReflectionSum N m : ℚ)) := by
  have hmQ : (2 * (m : ℚ)) ≠ 0 := by exact_mod_cast (by omega : 2 * m ≠ 0)
  have hnat : ((2 * m * braceletCount N m : ℕ) : ℚ) =
      ((braceletRotationSum N m + braceletReflectionSum N m : ℕ) : ℚ) :=
    congrArg Nat.cast (two_mul_braceletCount hm)
  push_cast at hnat; field_simp [hmQ]; linarith

/-- **Proposition `prop:bracelet` (`eq:Burnside_count`, real form)**: closed-form Burnside count
of binary bracelets $B(N, m)$ over $\mathbb{R}$. -/
theorem braceletCount_eq_burnside_real {N m : ℕ} (hm : 1 ≤ m) :
    (braceletCount N m : ℝ) = (1 / (2 * (m : ℝ))) *
      ((braceletRotationSum N m : ℝ) + (braceletReflectionSum N m : ℝ)) := by
  have h := congrArg ((↑) : ℚ → ℝ) (braceletCount_eq_burnside (N := N) hm)
  push_cast at h; exact h

/-- Equivalence between the Burnside rotation sum and Gupta's totient rotation sum
(`eq:second`). -/
theorem braceletRotationSum_eq_gupta {N m : ℕ} (hm : 1 ≤ m) :
    braceletRotationSum N m = guptaRotationSum N m := by
  rw [braceletRotationSum_def, guptaRotationSum_def]
  have hmaps : ∀ k ∈ Finset.range m, Nat.gcd m k ∈ m.divisors :=
    fun k _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left m k, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ d ∈ m.divisors,
      (∑ k ∈ (Finset.range m).filter (fun k ↦ Nat.gcd m k = d),
        if (m / Nat.gcd m k) ∣ N then (Nat.gcd m k).choose (N * Nat.gcd m k / m) else 0) =
      Nat.totient (m / d) * (if (m / d) ∣ N then d.choose (N * d / m) else 0) := fun d hd ↦ by
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2],
      Finset.sum_const, smul_eq_mul, ← Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd)]
  rw [Finset.sum_congr rfl hfib]
  have hinv : ∀ d ∈ m.divisors, m / (m / d) = d := fun d hd ↦
    have hdvd := Nat.dvd_of_mem_divisors hd
    Nat.div_eq_of_eq_mul_left
      (Nat.div_pos (Nat.le_of_dvd hm hdvd) (Nat.pos_of_dvd_of_pos hdvd hm))
      (Nat.mul_div_cancel' hdvd).symm
  have hd_mem : ∀ d ∈ m.divisors, m / d ∈ m.divisors := fun d hd ↦
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), by omega⟩
  have hbij : (∑ d ∈ m.divisors,
      Nat.totient (m / d) * (if (m / d) ∣ N then d.choose (N * d / m) else 0)) =
      ∑ q ∈ m.divisors, if q ∣ N then Nat.totient q * (m / q).choose (N / q) else 0 := by
    refine Finset.sum_nbij' (fun d ↦ m / d) (fun q ↦ m / q) hd_mem hd_mem hinv hinv
      fun d hd ↦ ?_
    split_ifs with hqN
    · rw [hinv d hd]
      have hmul : N * d = m * (N / (m / d)) := by
        have h1 := Nat.mul_div_cancel' hqN
        have h2 := Nat.mul_div_cancel' (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
        rw [hinv d hd] at h2
        calc N * d = m / d * (N / (m / d)) * d := congrArg (· * d) h1.symm
          _ = m / d * d * (N / (m / d)) := by ring
          _ = m * (N / (m / d)) := congrArg (· * _) h2
      rw [hmul, Nat.mul_div_cancel_left _ hm]
    · simp
  rw [hbij, ← Finset.sum_filter]; congr 1; ext q
  simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
  have hm0 : m ≠ 0 := by omega
  have hg0 : Nat.gcd m N ≠ 0 := fun h ↦ hm0 (Nat.gcd_eq_zero_iff.mp h).1
  exact ⟨fun ⟨⟨hqm, _⟩, hqN⟩ ↦ ⟨⟨hqm, hqN⟩, hg0⟩, fun ⟨⟨hqm, hqN⟩, _⟩ ↦ ⟨⟨hqm, hm0⟩, hqN⟩⟩

/-- Equivalence between the Burnside reflection sum $R(N, m)$ and Gupta's simplified reflection
term $R_2(N, m)$ (`eq:R2`). -/
theorem braceletReflectionSum_eq_gupta {N m : ℕ} (hm : 1 ≤ m) :
    braceletReflectionSum N m = guptaReflectionSum N m := by
  rw [braceletReflectionSum_def, guptaReflectionSum_def]
  simp only [← even_iff_two_dvd]
  by_cases hodd : Odd m
  · simp [hodd]
  · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd
    have hm_half : m / 2 = k := by omega
    have hm_sub_half : (m - 2) / 2 = k - 1 := by omega
    simp only [hodd, ↓reduceIte, hm_half, hm_sub_half]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    by_cases hN : Even N
    · simp only [hN, ↓reduceIte]; obtain ⟨s, rfl⟩ := even_iff_two_dvd.mp hN
      have h0 : 0 ≤ 2 * s ∧ Even (2 * s - 0) := ⟨by omega, ⟨s, by omega⟩⟩
      have h1 : ¬ (1 ≤ 2 * s ∧ Even (2 * s - 1)) := fun ⟨_, t, ht⟩ ↦ by omega
      simp only [h0, h1, ↓reduceIte, show (2 * s) / 2 = s by omega,
        show (2 * s - 0) / 2 = s by omega]
      rcases s with _ | t
      · simp [hk]
      · have h2t : 2 ≤ 2 * (t + 1) ∧ Even (2 * (t + 1) - 2) := ⟨by omega, ⟨t, by omega⟩⟩
        simp only [h2t, and_self, ↓reduceIte, show (2 * (t + 1) - 2) / 2 = t by omega,
          Nat.choose_zero_right, Nat.choose_self, one_mul, add_zero]
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [Nat.succ_sub_one, show r.choose (t + 1) + r.choose t = r.succ.choose (t + 1) by
          rw [add_comm]; exact Nat.choose_succ_succ r t, hk]; ring
    · simp only [hN, ↓reduceIte]; obtain ⟨s, rfl⟩ := Nat.not_even_iff_odd.mp hN
      have h0 : ¬ (0 ≤ 2 * s + 1 ∧ Even (2 * s + 1 - 0)) := fun ⟨_, t, ht⟩ ↦ by omega
      have h1 : 1 ≤ 2 * s + 1 ∧ Even (2 * s + 1 - 1) := ⟨by omega, ⟨s, by omega⟩⟩
      have h2 : ¬ (2 ≤ 2 * s + 1 ∧ Even (2 * s + 1 - 2)) := fun ⟨_, t, ht⟩ ↦ by omega
      simp only [h0, h1, h2, ↓reduceIte, show (2 * s + 1 - 1) / 2 = s by omega,
        show Nat.choose 2 1 = 2 by decide]; simp [hk]; ring

/-- Natural-number form of Gupta's bracelet count formula (`eq:second`, `eq:R2`). -/
theorem two_mul_braceletCount_eq_gupta {N m : ℕ} (hm : 1 ≤ m) :
    2 * m * braceletCount N m = guptaRotationSum N m + guptaReflectionSum N m := by
  rw [two_mul_braceletCount hm, braceletRotationSum_eq_gupta hm,
    braceletReflectionSum_eq_gupta hm]

/-- **Gupta's Bracelet Formula (`eq:second`, `eq:R2`, rational form)**: totient closed form for
$B(N, m)$ over $\mathbb{Q}$. -/
theorem braceletCount_eq_gupta {N m : ℕ} (hm : 1 ≤ m) :
    (braceletCount N m : ℚ) = (1 / (2 * (m : ℚ))) *
      ((guptaRotationSum N m : ℚ) + (guptaReflectionSum N m : ℚ)) := by
  rw [braceletCount_eq_burnside hm, braceletRotationSum_eq_gupta hm,
    braceletReflectionSum_eq_gupta hm]

/-- **Gupta's Bracelet Formula (`eq:second`, `eq:R2`, real form)**: totient closed form for
$B(N, m)$ over $\mathbb{R}$. -/
theorem braceletCount_eq_gupta_real {N m : ℕ} (hm : 1 ≤ m) :
    (braceletCount N m : ℝ) = (1 / (2 * (m : ℝ))) *
      ((guptaRotationSum N m : ℝ) + (guptaReflectionSum N m : ℝ)) := by
  rw [braceletCount_eq_burnside_real hm, braceletRotationSum_eq_gupta hm,
    braceletReflectionSum_eq_gupta hm]

end Papers.arxiv_2609_36088
