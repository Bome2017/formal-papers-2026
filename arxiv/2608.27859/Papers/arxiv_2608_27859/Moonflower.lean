module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhant Saraogi, "Improved Subexponential
   Upper Bounds for $3$-Restricted Matching Vector Families", arXiv:2608.27859 (v1),
   https://arxiv.org/abs/2608.27859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27859.Defs
public import Papers.arxiv_2608_27859.LinearAlgebra
public import Papers.arxiv_2608_27859.Multilinear

import PaperLib.NumericalAnalysis.LinearAlgebra.HSSMatrix
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Collision Classes and the Equal-Sum Moonflower Bound (Lemma 11)

This module formalizes Section 3 (collision classes $C_w^{(d)}$ and Lemma 11,
`lem:equal-sum-moonflower`) of Sidhant Saraogi, *"Improved Subexponential Upper Bounds for
$3$-Restricted Matching Vector Families"* (`arXiv:2608.27859v1`):

- **Subset sum $u_A$ and collision class $C_w^{(d)}$ (`main.tex` lines 3–12)**:
  `subsetSum u A = ∑ i ∈ A, u i` and
  `collisionClass u d w = {A ∈ ([K] choose d) : u_A = w}`.
- **Equal-sum moonflower bound (Lemma 11, `lem:equal-sum-moonflower`, `main.tex` lines 16–143)**:
  For any typical $3$-restricted MVF $(\mathcal{U}, \mathcal{V})$ modulo $m = p^a q^b$, every
  $w \in \mathbb{Z}_m^n$, and every $d \ge 1$, if $A_1, \dots, A_L \in C_w^{(d)}$ is a moonflower,
  then $L \le d((n + 1)^d + 1)$ (`equal_sum_moonflower_bound`).
- **Equal-level prime-power rank bound**: When a prime power $q^b \mid m$ ($b \ge 1$) satisfies
  $q^{b-1} \mid \alpha.\mathrm{val}$, $q^b \nmid \alpha.\mathrm{val}$,
  $q^{b-1} \mid \beta.\mathrm{val}$, and $q^b \nmid \beta.\mathrm{val}$, the Hadamard product of
  the shifted $\tau_q$-matrices yields the identity matrix $I_K$ over $\mathbb{F}_q$, giving
  $K \le (n + 1)^2$ (`card_le_add_one_sq_of_same_primePow_level`).
-/

namespace Papers.arxiv_2608_27859

open scoped Matrix

public section

/-! ## Part 1: Subset Sums $u_A$ and Collision Classes $C_w^{(d)}$ (`main.tex` lines 3–12) -/

/-- For a vector family $u : \mathrm{Fin}\ K \to \mathrm{Fin}\ n \to \mathbb{Z}_m$ and a subset
$A \subseteq [K]$, $u_A := \sum_{i \in A} u_i \in \mathbb{Z}_m^n$ (`main.tex` lines 4–6). -/
def subsetSum {K n m : ℕ} (u : Fin K → Fin n → ZMod m) (A : Finset (Fin K)) :
    Fin n → ZMod m :=
  ∑ i ∈ A, u i

theorem subsetSum_def {K n m : ℕ} (u : Fin K → Fin n → ZMod m) (A : Finset (Fin K)) :
    subsetSum u A = ∑ i ∈ A, u i := by
  rfl

@[simp]
theorem subsetSum_empty {K n m : ℕ} (u : Fin K → Fin n → ZMod m) :
    subsetSum u ∅ = 0 :=
  Finset.sum_empty

theorem subsetSum_insert {K n m : ℕ} (u : Fin K → Fin n → ZMod m)
    {i : Fin K} {A : Finset (Fin K)} (hi : i ∉ A) :
    subsetSum u (insert i A) = u i + subsetSum u A :=
  Finset.sum_insert hi

theorem subsetSum_erase_add {K n m : ℕ} (u : Fin K → Fin n → ZMod m)
    {i : Fin K} {A : Finset (Fin K)} (hi : i ∈ A) :
    subsetSum u (A.erase i) + u i = subsetSum u A :=
  Finset.sum_erase_add _ _ hi

@[simp]
theorem subsetSum_singleton {K n m : ℕ} (u : Fin K → Fin n → ZMod m) (i : Fin K) :
    subsetSum u {i} = u i :=
  Finset.sum_singleton _ _

theorem subsetSum_dotProduct {K n m : ℕ} (u : Fin K → Fin n → ZMod m)
    (A : Finset (Fin K)) (x : Fin n → ZMod m) :
    subsetSum u A ⬝ᵥ x = ∑ j ∈ A, (u j ⬝ᵥ x) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp [subsetSum]
  | @insert j A hj ih =>
    rw [subsetSum_insert u hj, add_dotProduct, ih, Finset.sum_insert hj]

/-- The collision class $C_w^{(d)} := \{A \in \binom{[K]}{d} : u_A = w\}$ of $d$-subsets of $[K]$
whose vectors in $\mathcal{U}$ sum to $w \in \mathbb{Z}_m^n$ (`main.tex` lines 7–12). -/
def collisionClass {K n m : ℕ} (u : Fin K → Fin n → ZMod m) (d : ℕ)
    (w : Fin n → ZMod m) : Finset (Finset (Fin K)) :=
  (Finset.powersetCard d Finset.univ).filter fun A ↦ subsetSum u A = w

theorem collisionClass_def {K n m : ℕ} (u : Fin K → Fin n → ZMod m) (d : ℕ)
    (w : Fin n → ZMod m) :
    collisionClass u d w =
      (Finset.powersetCard d Finset.univ).filter fun A ↦ subsetSum u A = w := by
  rfl

@[simp]
theorem mem_collisionClass_iff {K n m : ℕ} {u : Fin K → Fin n → ZMod m} {d : ℕ}
    {w : Fin n → ZMod m} {A : Finset (Fin K)} :
    A ∈ collisionClass u d w ↔ A.card = d ∧ subsetSum u A = w := by
  simp [collisionClass, Finset.mem_powersetCard]

/-- The collision classes $C_w^{(d)}$ partition $\binom{[K]}{d}$ as $w$ ranges over
$\mathbb{Z}_m^n$: $\sum_{w \in \mathbb{Z}_m^n} |C_w^{(d)}| = \binom{K}{d}$
(`main.tex` lines 187–191). -/
theorem sum_card_collisionClass_eq_choose {K n m : ℕ} [NeZero m]
    (u : Fin K → Fin n → ZMod m) (d : ℕ) :
    (∑ w : Fin n → ZMod m, (collisionClass u d w).card) = K.choose d := by
  unfold collisionClass
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := Finset.powersetCard d (Finset.univ : Finset (Fin K)))
    (t := (Finset.univ : Finset (Fin n → ZMod m)))
    (f := subsetSum u)
    (fun A _ ↦ Finset.mem_univ _)
  rw [← hpart, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ## Part 2: $\tau_q$-Indicator Rank Bounds and the Equal-Level Prime-Power Case -/

/-- Reduction of the inner-product matrix $M_{ij} = \langle u_j, v_i \rangle \in \mathbb{Z}_m$
modulo a prime-power divisor $q^b \mid m$ equals $X Y$ where $X_{ik} = (v_i(k) : \mathbb{Z}_{q^b})$
and $Y_{kj} = (u_j(k) : \mathbb{Z}_{q^b})$. -/
private theorem cast_dotProduct_eq_mul_apply {K n m q b : ℕ} (hdvd : q ^ b ∣ m)
    (u v : Fin K → Fin n → ZMod m) (i j : Fin K) :
    (ZMod.castHom hdvd (ZMod (q ^ b))) (u j ⬝ᵥ v i) =
      (Matrix.of (fun i' (k : Fin n) ↦ (ZMod.castHom hdvd (ZMod (q ^ b))) (v i' k)) *
        Matrix.of (fun (k : Fin n) j' ↦ (ZMod.castHom hdvd (ZMod (q ^ b))) (u j' k))) i j := by
  rw [Matrix.mul_apply, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [map_mul, mul_comm]

private theorem dvd_val_castHom_of_dvd {m d : ℕ} [NeZero m] (hdvd : d ∣ m)
    (x : ZMod m) {k : ℕ} (hkd : k ∣ d) (hkx : k ∣ x.val) :
    k ∣ ((ZMod.castHom hdvd (ZMod d)) x).val := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  exact Nat.dvd_mod_iff hkd |>.mpr hkx

private theorem not_dvd_val_castHom_of_not_dvd {m d : ℕ} [NeZero m] (hdvd : d ∣ m)
    (x : ZMod m) (hdx : ¬ d ∣ x.val) :
    ((ZMod.castHom hdvd (ZMod d)) x) ≠ 0 := by
  intro h0
  apply hdx
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at h0
  exact h0

/-- **Equal-level prime-power rank bound**: If $(u, v)$ is an $\{\alpha, \beta\}$-MVF in
$\mathbb{Z}_m^n$ and a prime power $q^b \mid m$ ($q$ prime, $b \ge 1$) satisfies
$q^{b-1} \mid \alpha.\mathrm{val}$, $q^b \nmid \alpha.\mathrm{val}$,
$q^{b-1} \mid \beta.\mathrm{val}$, and $q^b \nmid \beta.\mathrm{val}$, then
$K \le (n + 1)^2$. -/
theorem card_le_add_one_sq_of_same_primePow_level {K n m q b : ℕ} [NeZero m]
    {u v : Fin K → Fin n → ZMod m} {α β : ZMod m}
    (hMVF : IsSMatchingVectorFamily ({α, β} : Finset (ZMod m)) u v)
    (hq : q.Prime) (hb : 1 ≤ b) (hdvd : q ^ b ∣ m)
    (hα_low : q ^ (b - 1) ∣ α.val) (hα_high : ¬ q ^ b ∣ α.val)
    (hβ_low : q ^ (b - 1) ∣ β.val) (hβ_high : ¬ q ^ b ∣ β.val) :
    K ≤ (n + 1) ^ 2 := by
  have : Fact q.Prime := ⟨hq⟩
  have hqb_pos : 0 < q ^ b := Nat.pow_pos hq.pos
  have : NeZero (q ^ b) := ⟨ne_of_gt hqb_pos⟩
  have hpow_dvd : q ^ (b - 1) ∣ q ^ b := Nat.pow_dvd_pow q (by omega)
  let φ := ZMod.castHom hdvd (ZMod (q ^ b))
  let X : Matrix (Fin K) (Fin n) (ZMod (q ^ b)) := Matrix.of fun i k ↦ φ (v i k)
  let Y : Matrix (Fin n) (Fin K) (ZMod (q ^ b)) := Matrix.of fun k j ↦ φ (u j k)
  have hXY_apply : ∀ i j : Fin K, (X * Y) i j = φ (u j ⬝ᵥ v i) := fun i j ↦
    (cast_dotProduct_eq_mul_apply hdvd u v i j).symm
  have hXY_dvd : ∀ i j : Fin K, q ^ (b - 1) ∣ ((X * Y) i j).val := by
    intro i j
    rw [hXY_apply]
    by_cases hij : j = i
    · subst hij
      rw [hMVF.dotProduct_self, map_zero, ZMod.val_zero]
      exact dvd_zero _
    · have hmem := hMVF.dotProduct_mem_of_ne hij
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hα | hβ
      · rw [hα]; exact dvd_val_castHom_of_dvd hdvd α hpow_dvd hα_low
      · rw [hβ]; exact dvd_val_castHom_of_dvd hdvd β hpow_dvd hβ_low
  let Q : Matrix (Fin K) (Fin K) (ZMod q) := Matrix.of fun i j ↦ tauCoeff q b ((X * Y) i j)
  have hQ_rank : Q.rank ≤ n := rank_tauCoeff_mul_le_of_dvd_val hq hb X Y hXY_dvd
  let γ₁ : ZMod q := tauCoeff q b (φ α)
  let γ₂ : ZMod q := tauCoeff q b (φ β)
  have hγ₁_ne : γ₁ ≠ 0 := tauCoeff_ne_zero_of_dvd_of_ne_zero hq.pos hb
    (dvd_val_castHom_of_dvd hdvd α hpow_dvd hα_low)
    (not_dvd_val_castHom_of_not_dvd hdvd α hα_high)
  have hγ₂_ne : γ₂ ≠ 0 := tauCoeff_ne_zero_of_dvd_of_ne_zero hq.pos hb
    (dvd_val_castHom_of_dvd hdvd β hpow_dvd hβ_low)
    (not_dvd_val_castHom_of_not_dvd hdvd β hβ_high)
  let J : Matrix (Fin K) (Fin K) (ZMod q) :=
    Matrix.vecMulVec (fun _ : Fin K ↦ (1 : ZMod q)) (fun _ : Fin K ↦ (1 : ZMod q))
  have hJ : J.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  let A₁ : Matrix (Fin K) (Fin K) (ZMod q) := J + (-γ₁⁻¹) • Q
  let A₂ : Matrix (Fin K) (Fin K) (ZMod q) := J + (-γ₂⁻¹) • Q
  have hA₁_rank : A₁.rank ≤ n + 1 := by
    have hsmul : ((-γ₁⁻¹) • Q).rank ≤ Q.rank := by
      rw [Matrix.rank_smul_of_mem_nonZeroDivisors Q
        (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr (inv_ne_zero hγ₁_ne)))]
    calc A₁.rank ≤ J.rank + ((-γ₁⁻¹) • Q).rank := Matrix.rank_add_le _ _
      _ ≤ 1 + n := Nat.add_le_add hJ (hsmul.trans hQ_rank)
      _ = n + 1 := Nat.add_comm 1 n
  have hA₂_rank : A₂.rank ≤ n + 1 := by
    have hsmul : ((-γ₂⁻¹) • Q).rank ≤ Q.rank := by
      rw [Matrix.rank_smul_of_mem_nonZeroDivisors Q
        (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr (inv_ne_zero hγ₂_ne)))]
    calc A₂.rank ≤ J.rank + ((-γ₂⁻¹) • Q).rank := Matrix.rank_add_le _ _
      _ ≤ 1 + n := Nat.add_le_add hJ (hsmul.trans hQ_rank)
      _ = n + 1 := Nat.add_comm 1 n
  have hHad : A₁ ⊙ A₂ = (1 : Matrix (Fin K) (Fin K) (ZMod q)) := by
    ext i j
    simp only [Matrix.hadamard_apply, A₁, A₂, J, Q, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, mul_one, Matrix.of_apply, smul_eq_mul, neg_mul, hXY_apply,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp [hMVF.dotProduct_self, ZMod.tauCoeff_zero]
    · simp only [hij, ↓reduceIte]
      have hji : j ≠ i := Ne.symm hij
      have hmem := hMVF.dotProduct_mem_of_ne hji
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hα | hβ
      · rw [hα]
        have h1 : (1 : ZMod q) + -(γ₁⁻¹ * γ₁) = 0 := by
          rw [inv_mul_cancel₀ hγ₁_ne, add_neg_cancel]
        change (1 + -(γ₁⁻¹ * γ₁)) * (1 + -(γ₂⁻¹ * γ₁)) = 0
        rw [h1, zero_mul]
      · rw [hβ]
        have h2 : (1 : ZMod q) + -(γ₂⁻¹ * γ₂) = 0 := by
          rw [inv_mul_cancel₀ hγ₂_ne, add_neg_cancel]
        change (1 + -(γ₁⁻¹ * γ₂)) * (1 + -(γ₂⁻¹ * γ₂)) = 0
        rw [h2, mul_zero]
  calc K = Fintype.card (Fin K) := (Fintype.card_fin K).symm
    _ = (1 : Matrix (Fin K) (Fin K) (ZMod q)).rank := Matrix.rank_one.symm
    _ = (A₁ ⊙ A₂).rank := by rw [hHad]
    _ ≤ A₁.rank * A₂.rank := Matrix.rank_hadamard_le A₁ A₂
    _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul hA₁_rank hA₂_rank
    _ = (n + 1) ^ 2 := (sq (n + 1)).symm

/-! ## Part 3: Proof of Lemma 11 (`lem:equal-sum-moonflower`, `main.tex` lines 16–143) -/

/-- Decomposition of a sum $\sum_{j \in S} f(j)$ where $f(j) \in \{\alpha, \beta\}$ for all
$j \in S$: if $r = |\{j \in S : f(j) = \alpha\}|$, then
$\sum_{j \in S} f(j) = r \cdot \alpha + (|S| - r) \cdot \beta$. -/
private theorem sum_eq_count_alpha_add_sub_beta {ι R : Type*} [AddCommMonoid R]
    (S : Finset ι) (f : ι → R) (α β : R) [DecidablePred fun j ↦ f j = α]
    (hmem : ∀ j ∈ S, f j = α ∨ f j = β) :
    (∑ j ∈ S, f j) =
      (S.filter fun j ↦ f j = α).card • α +
        (S.card - (S.filter fun j ↦ f j = α).card) • β := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun j ↦ f j = α)]
  congr 1
  · trans (∑ _j ∈ S.filter (fun j ↦ f j = α), α)
    · refine Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
    · rw [Finset.sum_const]
  · trans (∑ _j ∈ S.filter (fun j ↦ ¬ f j = α), β)
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_filter.mp hj with ⟨hjS, hjnot⟩
      rcases hmem j hjS with hα | hβ
      · exact False.elim (hjnot hα)
      · exact hβ
    · rw [Finset.sum_const]
      congr 1
      have hcard := Finset.card_filter_add_card_filter_not (fun j ↦ f j = α) (s := S)
      omega

/-- Pigeonhole principle on `Fin L → Fin d` for $d \ge 1$: there exists $\ell : \mathrm{Fin}\ d$
whose fiber $H = \{h : \mathrm{Fin}\ L \mid \mathrm{ idx}(h) = \ell\}$ satisfies
$L \le d \cdot |H|$. -/
private theorem exists_fiber_card_mul_ge {L d : ℕ} (hd : 1 ≤ d) (idx : Fin L → Fin d) :
    ∃ ℓ : Fin d, L ≤ d * (Finset.univ.filter fun h : Fin L ↦ idx h = ℓ).card := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
  rcases Finset.exists_max_image Finset.univ
    (fun ℓ : Fin d ↦ (Finset.univ.filter fun h : Fin L ↦ idx h = ℓ).card) hne with
    ⟨ℓ₀, _, hmax⟩
  refine ⟨ℓ₀, ?_⟩
  have hsum : L = ∑ ℓ : Fin d, (Finset.univ.filter fun h : Fin L ↦ idx h = ℓ).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin L)))
      (t := (Finset.univ : Finset (Fin d)))
      (f := idx)
      (fun h _ ↦ Finset.mem_univ _)
    simpa using h1
  calc L = ∑ ℓ : Fin d, (Finset.univ.filter fun h : Fin L ↦ idx h = ℓ).card := hsum
    _ ≤ ∑ _ℓ : Fin d, (Finset.univ.filter fun h : Fin L ↦ idx h = ℓ₀).card :=
      Finset.sum_le_sum fun ℓ hℓ ↦ hmax ℓ hℓ
    _ = d * (Finset.univ.filter fun h : Fin L ↦ idx h = ℓ₀).card := by
      simp [Finset.sum_const]

/-- **Equal-sum moonflower bound from a prime-power separator (`main.tex` lines 16–143)**:
Suppose $(u, v)$ is an $\{\alpha, \beta\}$-matching vector family in $\mathbb{Z}_m^n$ with
$\beta \ne 0$, and $q^b \mid m$ ($q$ prime, $b \ge 1$) satisfies
$q^{b-1} \mid \alpha.\mathrm{val}$, $q^b \nmid \alpha.\mathrm{val}$, and
$q^b \mid \beta.\mathrm{val}$. Then for every $w \in \mathbb{Z}_m^n$, every $d \ge 1$, and every
moonflower $A_1, \dots, A_L \in C_w^{(d)}$, we have
$$L \le d \left((n + 1)^d + 1\right).$$ -/
theorem equal_sum_moonflower_bound_of_primePow_dvd {K n m q b : ℕ} [NeZero m]
    {u v : Fin K → Fin n → ZMod m} {α β : ZMod m}
    (hMVF : IsSMatchingVectorFamily ({α, β} : Finset (ZMod m)) u v)
    (hβ_ne : β ≠ 0) (hq : q.Prime) (hb : 1 ≤ b) (hdvd : q ^ b ∣ m)
    (hα_low : q ^ (b - 1) ∣ α.val) (hα_high : ¬ q ^ b ∣ α.val)
    (hβ_div : q ^ b ∣ β.val)
    (w : Fin n → ZMod m) {d L : ℕ} (hd : 1 ≤ d)
    (A : Fin L → Finset (Fin K))
    (hA_mem : ∀ h : Fin L, A h ∈ collisionClass u d w)
    (hA_mf : IsMoonflower A) :
    L ≤ d * ((n + 1) ^ d + 1) := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hqb_pos : 0 < q ^ b := Nat.pow_pos hq.pos
  have : NeZero (q ^ b) := ⟨ne_of_gt hqb_pos⟩
  have hpow_dvd : q ^ (b - 1) ∣ q ^ b := Nat.pow_dvd_pow q (by omega)
  have hα_ne_zero : α ≠ 0 := by
    intro h0
    apply hα_high
    rw [h0, ZMod.val_zero]
    exact dvd_zero _
  have hα_ne_β : α ≠ β := by
    intro heq
    apply hα_high
    rw [heq]
    exact hβ_div
  -- Step 1: Moving from ℤ_m to 𝔽_q (`main.tex` lines 39–62).
  let φ := ZMod.castHom hdvd (ZMod (q ^ b))
  let X : Matrix (Fin K) (Fin n) (ZMod (q ^ b)) := Matrix.of fun i k ↦ φ (v i k)
  let Y : Matrix (Fin n) (Fin K) (ZMod (q ^ b)) := Matrix.of fun k j ↦ φ (u j k)
  have hXY_apply : ∀ i j : Fin K, (X * Y) i j = φ (u j ⬝ᵥ v i) := fun i j ↦
    (cast_dotProduct_eq_mul_apply hdvd u v i j).symm
  have hφβ : φ β = 0 := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    exact hβ_div
  have hXY_dvd : ∀ i j : Fin K, q ^ (b - 1) ∣ ((X * Y) i j).val := by
    intro i j
    rw [hXY_apply]
    by_cases hij : j = i
    · subst hij
      rw [hMVF.dotProduct_self, map_zero, ZMod.val_zero]
      exact dvd_zero _
    · have hmem := hMVF.dotProduct_mem_of_ne hij
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hα | hβ
      · rw [hα]; exact dvd_val_castHom_of_dvd hdvd α hpow_dvd hα_low
      · rw [hβ, hφβ, ZMod.val_zero]; exact dvd_zero _
  let Q : Matrix (Fin K) (Fin K) (ZMod q) := Matrix.of fun i j ↦ tauCoeff q b ((X * Y) i j)
  have hQ_rank : Q.rank ≤ n := rank_tauCoeff_mul_le_of_dvd_val hq hb X Y hXY_dvd
  let γ : ZMod q := tauCoeff q b (φ α)
  have hγ_ne : γ ≠ 0 := tauCoeff_ne_zero_of_dvd_of_ne_zero hq.pos hb
    (dvd_val_castHom_of_dvd hdvd α hpow_dvd hα_low)
    (not_dvd_val_castHom_of_not_dvd hdvd α hα_high)
  let PiMat : Matrix (Fin K) (Fin K) (ZMod q) := γ⁻¹ • Q
  have hPi_rank : PiMat.rank ≤ n := by
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors Q
      (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hγ_ne))]
    exact hQ_rank
  have hPi_apply : ∀ i j : Fin K,
      PiMat i j = if u j ⬝ᵥ v i = α then (1 : ZMod q) else 0 := by
    intro i j
    dsimp [PiMat, Q]
    rw [hXY_apply]
    by_cases hij : j = i
    · subst hij
      rw [hMVF.dotProduct_self]
      simp [Ne.symm hα_ne_zero, ZMod.tauCoeff_zero]
    · have hmem := hMVF.dotProduct_mem_of_ne hij
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hα | hβ
      · simp [hα, γ, inv_mul_cancel₀ hγ_ne]
      · simp [hβ, Ne.symm hα_ne_β, hφβ, ZMod.tauCoeff_zero]
  -- Step 2: From elements to sums (`main.tex` lines 63–112).
  choose i_u hi_mem hi_notMem using fun h : Fin L ↦ (Finset.isMoonflower_iff A).mp hA_mf h
  have hA_card : ∀ t : Fin L, (A t).card = d :=
    fun t ↦ (mem_collisionClass_iff.mp (hA_mem t)).1
  have hA_sum : ∀ t : Fin L, subsetSum u (A t) = w :=
    fun t ↦ (mem_collisionClass_iff.mp (hA_mem t)).2
  let alphaCount (h t : Fin L) : ℕ :=
    ((A t).filter fun j ↦ u j ⬝ᵥ v (i_u h) = α).card
  have hℓ_lt : ∀ h : Fin L, alphaCount h h < d := by
    intro h
    have hsub : ((A h).filter fun j ↦ u j ⬝ᵥ v (i_u h) = α) ⊆ (A h).erase (i_u h) := by
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjA, hjα⟩
      refine Finset.mem_erase.mpr ⟨?_, hjA⟩
      intro hjeq
      subst hjeq
      rw [hMVF.dotProduct_self] at hjα
      exact hα_ne_zero hjα.symm
    have hle : alphaCount h h ≤ (A h).card - 1 := by
      simpa [alphaCount, Finset.card_erase_of_mem (hi_mem h)] using Finset.card_le_card hsub
    rw [hA_card h] at hle
    omega
  rcases exists_fiber_card_mul_ge hd (fun h : Fin L ↦ (⟨alphaCount h h, hℓ_lt h⟩ : Fin d)) with
    ⟨⟨ℓ, hℓ_d⟩, hL_le⟩
  let H_finset : Finset (Fin L) :=
    Finset.univ.filter fun h : Fin L ↦ (⟨alphaCount h h, hℓ_lt h⟩ : Fin d) = ⟨ℓ, hℓ_d⟩
  have hH_ell : ∀ h ∈ H_finset, alphaCount h h = ℓ := by
    intro h hh
    have h1 := (Finset.mem_filter.mp hh).2
    exact congrArg Fin.val h1
  -- Inner-product identity along the diagonal block (h, h) and off-diagonal block (h, t).
  have hdiag_sum : ∀ h : Fin L,
      w ⬝ᵥ v (i_u h) = (alphaCount h h) • α + (d - 1 - alphaCount h h) • β := by
    intro h
    rw [← hA_sum h, subsetSum_dotProduct,
      ← Finset.sum_erase_add _ _ (hi_mem h), hMVF.dotProduct_self, add_zero]
    have hmem_erase : ∀ j ∈ (A h).erase (i_u h),
        u j ⬝ᵥ v (i_u h) = α ∨ u j ⬝ᵥ v (i_u h) = β := by
      intro j hj
      have hj_ne : j ≠ i_u h := Finset.ne_of_mem_erase hj
      have hm := hMVF.dotProduct_mem_of_ne hj_ne
      simpa using hm
    have hfilter_eq : (((A h).erase (i_u h)).filter fun j ↦ u j ⬝ᵥ v (i_u h) = α) =
        ((A h).filter fun j ↦ u j ⬝ᵥ v (i_u h) = α) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨⟨_, hjA⟩, hjα⟩ ↦ ⟨hjA, hjα⟩, fun ⟨hjA, hjα⟩ ↦ ⟨⟨?_, hjA⟩, hjα⟩⟩
      intro hjeq
      subst hjeq
      rw [hMVF.dotProduct_self] at hjα
      exact hα_ne_zero hjα.symm
    rw [sum_eq_count_alpha_add_sub_beta ((A h).erase (i_u h))
      (fun j ↦ u j ⬝ᵥ v (i_u h)) α β hmem_erase,
      hfilter_eq, Finset.card_erase_of_mem (hi_mem h), hA_card h]
  have hoff_sum : ∀ {h t : Fin L}, t ≠ h →
      w ⬝ᵥ v (i_u h) = (alphaCount h t) • α + (d - alphaCount h t) • β := by
    intro h t hth
    rw [← hA_sum t, subsetSum_dotProduct]
    have hmem_At : ∀ j ∈ A t, u j ⬝ᵥ v (i_u h) = α ∨ u j ⬝ᵥ v (i_u h) = β := by
      intro j hj
      have hj_ne : j ≠ i_u h := fun hjeq ↦ hi_notMem h t hth (hjeq ▸ hj)
      have hm := hMVF.dotProduct_mem_of_ne hj_ne
      simpa using hm
    rw [sum_eq_count_alpha_add_sub_beta (A t) (fun j ↦ u j ⬝ᵥ v (i_u h)) α β hmem_At,
      hA_card t]
  -- Crucially, for h, t ∈ H_finset with h ≠ t, alphaCount h t ≠ ℓ (`main.tex` lines 108–109).
  have hcount_ne_ell : ∀ {h t : Fin L}, h ∈ H_finset → t ≠ h → alphaCount h t ≠ ℓ := by
    intro h t hh hth heq
    have h1 := hdiag_sum h
    have h2 := hoff_sum hth
    rw [hH_ell h hh] at h1
    rw [heq] at h2
    have h3 : ℓ • α + (d - ℓ) • β = ℓ • α + (d - 1 - ℓ) • β := h2.symm.trans h1
    have h4 : (d - ℓ) • β = (d - 1 - ℓ) • β := add_left_cancel h3
    have hsub_eq : d - ℓ = (d - 1 - ℓ) + 1 := by omega
    rw [hsub_eq, add_nsmul, one_nsmul] at h4
    have hβ0 : β = 0 := add_left_cancel (h4.trans (add_zero ((d - 1 - ℓ) • β)).symm)
    exact hβ_ne hβ0
  -- Step 3: Designing the polynomial method matrix (`main.tex` lines 114–142).
  let H := {h : Fin L // h ∈ H_finset}
  let g : Finset (Fin d) → ZMod q := fun S ↦ if S.card = ℓ then 0 else 1
  let f : MvPolynomial (Fin d) (ZMod q) := MvPolynomial.multilinearInterpolant g
  have hf_multi : IsMultilinear f := MvPolynomial.mem_restrictDegree_one_multilinearInterpolant g
  -- Orderings A_t = {j_{t, 1}, ..., j_{t, d}} via `(A t).equivFin.symm : Fin d ≃ A t`.
  let enumAt (t : Fin L) : Fin d ≃ {j : Fin K // j ∈ A t} :=
    ((A t).equivFin.trans (Equiv.cast (congrArg Fin (hA_card t)))).symm
  let j_idx (t : H) (r : Fin d) : Fin K := (enumAt t.1 r).1
  let B : Fin d → Matrix H H (ZMod q) := fun r ↦
    PiMat.submatrix (fun h : H ↦ i_u h.1) (fun t : H ↦ j_idx t r)
  have hB_rank : ∀ r : Fin d, (B r).rank ≤ n := fun r ↦
    (PiMat.rank_submatrix_le _ _).trans hPi_rank
  let P : Matrix H H (ZMod q) := Matrix.evalMatrix f B
  have hP_upper : P.rank ≤ (n + 1) ^ d :=
    rank_evalMatrix_multilinear_le B hB_rank hf_multi
  -- Verify P_{h, t} = if h = t then 0 else 1 (`P = J - I`).
  have hP_entries : ∀ h t : H, P h t = if h = t then 0 else 1 := by
    intro h t
    dsimp only [P]
    rw [Matrix.evalMatrix_apply]
    let S_ht : Finset (Fin d) :=
      Finset.univ.filter fun r : Fin d ↦ u (j_idx t r) ⬝ᵥ v (i_u h.1) = α
    have hvec_eq : (fun r : Fin d ↦ B r h t) = MvPolynomial.boolCubeVec S_ht := by
      ext r
      dsimp only [B]
      rw [Matrix.submatrix_apply, hPi_apply, MvPolynomial.boolCubeVec_apply]
      simp [S_ht]
    have hcard_S : S_ht.card = alphaCount h.1 t.1 := by
      dsimp [S_ht, alphaCount]
      refine Finset.card_bij (fun (r : Fin d) _ ↦ j_idx t r) ?_ ?_ ?_
      · intro r hr
        have hrα : u (j_idx t r) ⬝ᵥ v (i_u h.1) = α := (Finset.mem_filter.mp hr).2
        exact Finset.mem_filter.mpr ⟨(enumAt t.1 r).2, hrα⟩
      · intro r₁ _ r₂ _ heq
        exact (enumAt t.1).injective (Subtype.ext heq)
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjA, hjα⟩
        refine ⟨(enumAt t.1).symm ⟨j, hjA⟩, ?_, ?_⟩
        · simp [j_idx, hjα]
        · simp [j_idx]
    rw [hvec_eq]
    dsimp only [f]
    rw [MvPolynomial.eval_multilinearInterpolant]
    dsimp [g]
    rw [hcard_S]
    by_cases hht : h = t
    · subst hht
      simp [hH_ell h.1 h.2]
    · have hval_ne : t.1 ≠ h.1 := fun heq ↦ hht (Subtype.ext heq.symm)
      have hne_ell : alphaCount h.1 t.1 ≠ ℓ := hcount_ne_ell h.2 hval_ne
      simp [hht, hne_ell]
  have hP_lower : Fintype.card H - 1 ≤ P.rank :=
    card_sub_one_le_rank_vecMulVec_sub_one hP_entries
  have hH_card_le : H_finset.card ≤ (n + 1) ^ d + 1 := by
    have h1 : Fintype.card H - 1 ≤ (n + 1) ^ d := hP_lower.trans hP_upper
    rw [Fintype.card_coe] at h1
    omega
  calc L ≤ d * H_finset.card := hL_le
    _ ≤ d * ((n + 1) ^ d + 1) := Nat.mul_le_mul_left d hH_card_le

/-- **Lemma 11 (`lem:equal-sum-moonflower`, `main.tex` lines 16–25)**: Let
$(\mathcal{U}, \mathcal{V})$ be a typical $3$-restricted MVF modulo $m = p^a q^b$. For every
$w \in \mathbb{Z}_m^n$ and every $d \ge 1$, if $A_1, \dots, A_L \in C_w^{(d)}$ is a moonflower,
then $L \le d((n + 1)^d + 1)$. -/
theorem equal_sum_moonflower_bound {K n m : ℕ}
    {u v : Fin K → Fin n → ZMod m} (hTyp : IsTypicalThreeRestrictedMVF u v)
    (w : Fin n → ZMod m) {d L : ℕ} (hd : 1 ≤ d)
    (A : Fin L → Finset (Fin K))
    (hA_mem : ∀ h : Fin L, A h ∈ collisionClass u d w)
    (hA_mf : IsMoonflower A) :
    L ≤ d * ((n + 1) ^ d + 1) := by
  have : NeZero m := hTyp.neZero_m
  rw [isTypicalThreeRestrictedMVF_iff] at hTyp
  rcases hTyp with ⟨p, q, a, b, α, β, _, hq, _, _, hb, hm, hMVF, hα_dvd, hα_ndvd, hβ_dvd, hβ_ndvd⟩
  have hdvd : q ^ b ∣ m := ⟨p ^ a, hm.trans (mul_comm _ _)⟩
  have hα_low : q ^ (b - 1) ∣ α.val :=
    (dvd_mul_left (q ^ (b - 1)) (p ^ a)).trans hα_dvd
  have hβ_div : q ^ b ∣ β.val :=
    (dvd_mul_left (q ^ b) (p ^ (a - 1))).trans hβ_dvd
  have hβ_ne : β ≠ 0 := by
    intro h0
    apply hβ_ndvd
    rw [h0, ZMod.val_zero]
    exact dvd_zero _
  exact equal_sum_moonflower_bound_of_primePow_dvd hMVF hβ_ne
    hq hb hdvd hα_low hα_ndvd hβ_div w hd A hA_mem hA_mf

end

end Papers.arxiv_2608_27859
