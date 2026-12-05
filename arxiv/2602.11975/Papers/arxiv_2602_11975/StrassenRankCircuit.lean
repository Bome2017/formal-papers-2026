module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Radu Curticapean, Petteri
   Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang, "Beyond Bilinear Complexity: What
   Works and What Breaks with Many Modes?", arXiv:2602.11975, https://arxiv.org/abs/2602.11975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11975.GraphExponents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strassen's 3-tensor rank-circuit inequality and submultiplicativity on matchings

This module establishes:

* `tensorRank_le_six_mul_circuitComplexity`: Strassen's homogenization inequality
  `R(T) ≤ 6 · C(T)` for every 3-mode tensor `T` over any commutative semiring `F`.
* `IsSubmultOn`: submultiplicativity of arithmetic circuit complexity on `d`-mode tensors.
* `circuitComplexity_simpleMatching_le` and `circuitComplexity_multiMatching_le`: exact linear
  circuit bounds `C(T_{M, N}) ≤ 2 |V| N^b` for matchings of multiplicity `≤ b`.
* `lem_submult_general`: Lemma 4.2 (`lem:submult-general`) for graphs partitioned into `t`
  matchings under submultiplicativity.
* `thm_submult_4mode_omega_two`: Theorem 4.1 — submultiplicativity of `C` on 4-mode tensors
  implies `ω = 2`.
-/

public section

namespace Papers.arxiv_2602_11975

open Finset MvPolynomial

/-! ### Strassen's inequality `R(T) ≤ 6 · C(T)` for 3-mode tensors -/

section Strassen3Tensor

variable {F : Type*} [CommSemiring F] {X : Fin 3 → Type*}

private abbrev Var3 (X : Fin 3 → Type*) := Σ i : Fin 3, X i

private noncomputable def m0 (P : MvPolynomial (Var3 X) F) : F :=
  P.coeff 0

private noncomputable def m1 (P : MvPolynomial (Var3 X) F) (i : Fin 3) (x : X i) : F :=
  P.coeff (Finsupp.single ⟨i, x⟩ 1)

private noncomputable def m2 (P : MvPolynomial (Var3 X) F) (i j : Fin 3)
    (x : X i) (y : X j) : F :=
  P.coeff (Finsupp.single ⟨i, x⟩ 1 + Finsupp.single ⟨j, y⟩ 1)

private noncomputable def m3 (P : MvPolynomial (Var3 X) F) (idx : ∀ i : Fin 3, X i) : F :=
  P.coeff (Finsupp.single ⟨0, idx 0⟩ 1 + Finsupp.single ⟨1, idx 1⟩ 1 +
    Finsupp.single ⟨2, idx 2⟩ 1)

private theorem coeff_mul_pair_one {σ : Type*}
    (P Q : MvPolynomial σ F) {a b : σ} (hab : a ≠ b) :
    (P * Q).coeff (Finsupp.single a 1 + Finsupp.single b 1) =
      P.coeff 0 * Q.coeff (Finsupp.single a 1 + Finsupp.single b 1) +
        P.coeff (Finsupp.single a 1 + Finsupp.single b 1) * Q.coeff 0 +
        P.coeff (Finsupp.single a 1) * Q.coeff (Finsupp.single b 1) +
        P.coeff (Finsupp.single b 1) * Q.coeff (Finsupp.single a 1) := by
  classical
  rw [MvPolynomial.coeff_mul]
  let sa : σ →₀ ℕ := Finsupp.single a 1
  let sb : σ →₀ ℕ := Finsupp.single b 1
  let e : (Bool × Bool) → (σ →₀ ℕ) × (σ →₀ ℕ) := fun p =>
    ((if p.1 then sa else 0) + (if p.2 then sb else 0),
     (if p.1 then 0 else sa) + (if p.2 then 0 else sb))
  have hinj : Function.Injective e := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    have h1 := congrArg (fun p => p.1 a) h
    have h2 := congrArg (fun p => p.1 b) h
    simp only [e, sa, sb, Finsupp.add_apply] at h1 h2
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
      simp [hab, hab.symm] at h1 h2 ⊢
  have himg : Finset.univ.image e = Finset.antidiagonal (sa + sb) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_antidiagonal]
    constructor
    · rintro ⟨⟨p1, p2⟩, h⟩
      have hu := congrArg Prod.fst h
      have hv := congrArg Prod.snd h
      subst hu; subst hv
      cases p1 <;> cases p2 <;> simp [e, add_comm]
    · intro huv
      have hother : ∀ c, c ≠ a → c ≠ b → u c = 0 ∧ v c = 0 := fun c hca hcb => by
        have := congrArg (fun f => f c) huv
        simp [sa, sb, hca.symm, hcb.symm] at this
        omega
      have ha : u a + v a = 1 := by
        have := congrArg (fun f => f a) huv
        simpa [sa, sb, hab.symm] using this
      have hb : u b + v b = 1 := by
        have := congrArg (fun f => f b) huv
        simpa [sa, sb, hab] using this
      refine ⟨(decide (u a = 1), decide (u b = 1)), ?_⟩
      apply Prod.ext
      · ext c
        by_cases hca : c = a
        · subst hca; dsimp only [e]; split_ifs <;>
            simp_all [sa, sb, hab.symm] <;> omega
        · by_cases hcb : c = b
          · subst hcb; dsimp only [e]; split_ifs <;>
              simp_all [sa, sb] <;> omega
          · have h0 := (hother c hca hcb).1
            dsimp only [e]; split_ifs <;>
              simp [sa, sb, Ne.symm hca, Ne.symm hcb, h0]
      · ext c
        by_cases hca : c = a
        · subst hca; dsimp only [e]; split_ifs <;>
            simp_all [sa, sb, hab.symm] <;> omega
        · by_cases hcb : c = b
          · subst hcb; dsimp only [e]; split_ifs <;>
              simp_all [sa, sb] <;> omega
          · have h0 := (hother c hca hcb).2
            dsimp only [e]; split_ifs <;>
              simp [sa, sb, Ne.symm hca, Ne.symm hcb, h0]
  rw [← himg, Finset.sum_image (fun x _ y _ h => hinj h)]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e, ↓reduceIte, Bool.false_eq_true, add_zero, zero_add]
  ring

private theorem coeff_mul_triple_one {σ : Type*}
    (P Q : MvPolynomial σ F) {a b c : σ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (P * Q).coeff (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) =
      P.coeff 0 * Q.coeff (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) +
        P.coeff (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) * Q.coeff 0 +
        P.coeff (Finsupp.single a 1) * Q.coeff (Finsupp.single b 1 + Finsupp.single c 1) +
        P.coeff (Finsupp.single b 1 + Finsupp.single c 1) * Q.coeff (Finsupp.single a 1) +
        P.coeff (Finsupp.single b 1) * Q.coeff (Finsupp.single a 1 + Finsupp.single c 1) +
        P.coeff (Finsupp.single a 1 + Finsupp.single c 1) * Q.coeff (Finsupp.single b 1) +
        P.coeff (Finsupp.single c 1) * Q.coeff (Finsupp.single a 1 + Finsupp.single b 1) +
        P.coeff (Finsupp.single a 1 + Finsupp.single b 1) * Q.coeff (Finsupp.single c 1) := by
  classical
  rw [MvPolynomial.coeff_mul]
  let sa : σ →₀ ℕ := Finsupp.single a 1
  let sb : σ →₀ ℕ := Finsupp.single b 1
  let sc : σ →₀ ℕ := Finsupp.single c 1
  let e : (Bool × Bool × Bool) → (σ →₀ ℕ) × (σ →₀ ℕ) := fun p =>
    ((if p.1 then sa else 0) + (if p.2.1 then sb else 0) + (if p.2.2 then sc else 0),
     (if p.1 then 0 else sa) + (if p.2.1 then 0 else sb) + (if p.2.2 then 0 else sc))
  have hinj : Function.Injective e := by
    rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
    have h1 := congrArg (fun p => p.1 a) h
    have h2 := congrArg (fun p => p.1 b) h
    have h3 := congrArg (fun p => p.1 c) h
    simp only [e, sa, sb, sc, Finsupp.add_apply] at h1 h2 h3
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;>
      simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm] at h1 h2 h3 ⊢
  have himg : Finset.univ.image e = Finset.antidiagonal (sa + sb + sc) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_antidiagonal]
    constructor
    · rintro ⟨⟨p1, p2, p3⟩, h⟩
      have hu := congrArg Prod.fst h
      have hv := congrArg Prod.snd h
      subst hu; subst hv
      cases p1 <;> cases p2 <;> cases p3 <;> simp [e] <;> abel
    · intro huv
      have hother : ∀ d, d ≠ a → d ≠ b → d ≠ c → u d = 0 ∧ v d = 0 := fun d hda hdb hdc => by
        have := congrArg (fun f => f d) huv
        simp [sa, sb, sc, hda.symm, hdb.symm, hdc.symm] at this
        omega
      have ha : u a + v a = 1 := by
        have := congrArg (fun f => f a) huv
        simpa [sa, sb, sc, hab.symm, hac.symm] using this
      have hb : u b + v b = 1 := by
        have := congrArg (fun f => f b) huv
        simpa [sa, sb, sc, hab, hbc.symm] using this
      have hc : u c + v c = 1 := by
        have := congrArg (fun f => f c) huv
        simpa [sa, sb, sc, hac, hbc] using this
      refine ⟨(decide (u a = 1), decide (u b = 1), decide (u c = 1)), ?_⟩
      apply Prod.ext
      · ext d
        by_cases hda : d = a
        · subst hda; dsimp only [e]; split_ifs <;>
            simp_all [sa, sb, sc, hab.symm, hac.symm] <;> omega
        · by_cases hdb : d = b
          · subst hdb; dsimp only [e]; split_ifs <;>
              simp_all [sa, sb, sc] <;> omega
          · by_cases hdc : d = c
            · subst hdc; dsimp only [e]; split_ifs <;>
                simp_all [sa, sb, sc] <;> omega
            · have h0 := (hother d hda hdb hdc).1
              dsimp only [e]; split_ifs <;>
                simp [sa, sb, sc, Ne.symm hda, Ne.symm hdb, Ne.symm hdc, h0]
      · ext d
        by_cases hda : d = a
        · subst hda; dsimp only [e]; split_ifs <;>
            simp_all [sa, sb, sc, hab.symm, hac.symm] <;> omega
        · by_cases hdb : d = b
          · subst hdb; dsimp only [e]; split_ifs <;>
              simp_all [sa, sb, sc] <;> omega
          · by_cases hdc : d = c
            · subst hdc; dsimp only [e]; split_ifs <;>
                simp_all [sa, sb, sc] <;> omega
            · have h0 := (hother d hda hdb hdc).2
              dsimp only [e]; split_ifs <;>
                simp [sa, sb, sc, Ne.symm hda, Ne.symm hdb, Ne.symm hdc, h0]
  rw [← himg, Finset.sum_image (fun x _ y _ h => hinj h)]
  simp_rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e, ↓reduceIte, Bool.false_eq_true, add_zero, zero_add]
  ring

/-- A rank-1 bilinear basis on pairs of modes `(0,1)`, `(0,2)`, `(1,2)`. -/
private structure BilinBasis (F : Type*) (X : Fin 3 → Type*) where
  n01 : ℕ
  l01 : Fin n01 → (X 0 → F) × (X 1 → F)
  n02 : ℕ
  l02 : Fin n02 → (X 0 → F) × (X 2 → F)
  n12 : ℕ
  l12 : Fin n12 → (X 1 → F) × (X 2 → F)

/-- A polynomial `P` is represented in a `BilinBasis B` if its three bilinear parts lie in the
spans of `B.l01`, `B.l02`, `B.l12`, and its trilinear part lies in the corresponding tensor-sum
span of rank at most `B.n01 + B.n02 + B.n12`. -/
private def InBasis (B : BilinBasis F X) (P : MvPolynomial (Var3 X) F) : Prop :=
  (∃ c : Fin B.n01 → F, ∀ x y, m2 P 0 1 x y = ∑ r, c r * (B.l01 r).1 x * (B.l01 r).2 y) ∧
  (∃ c : Fin B.n02 → F, ∀ x z, m2 P 0 2 x z = ∑ r, c r * (B.l02 r).1 x * (B.l02 r).2 z) ∧
  (∃ c : Fin B.n12 → F, ∀ y z, m2 P 1 2 y z = ∑ r, c r * (B.l12 r).1 y * (B.l12 r).2 z) ∧
  (∃ (w01 : Fin B.n01 → X 2 → F) (w02 : Fin B.n02 → X 1 → F) (w12 : Fin B.n12 → X 0 → F),
    ∀ idx, m3 P idx =
      (∑ r, (B.l01 r).1 (idx 0) * (B.l01 r).2 (idx 1) * w01 r (idx 2)) +
      (∑ r, (B.l02 r).1 (idx 0) * w02 r (idx 1) * (B.l02 r).2 (idx 2)) +
      (∑ r, w12 r (idx 0) * (B.l12 r).1 (idx 1) * (B.l12 r).2 (idx 2)))

private theorem inBasis_const (B : BilinBasis F X) (a : F) :
    InBasis B (MvPolynomial.C a) := by
  classical
  refine ⟨⟨0, fun x y => ?_⟩, ⟨0, fun x z => ?_⟩, ⟨0, fun y z => ?_⟩,
    ⟨0, 0, 0, fun idx => ?_⟩⟩
  · have hne : (Finsupp.single (⟨0, x⟩ : Var3 X) 1 + Finsupp.single ⟨1, y⟩ 1) ≠ 0 := fun h => by
      have := congrArg (fun f => f ⟨0, x⟩) h; simp at this
    rw [m2, MvPolynomial.coeff_C]; simp [hne.symm]
  · have hne : (Finsupp.single (⟨0, x⟩ : Var3 X) 1 + Finsupp.single ⟨2, z⟩ 1) ≠ 0 := fun h => by
      have := congrArg (fun f => f ⟨0, x⟩) h; simp at this
    rw [m2, MvPolynomial.coeff_C]; simp [hne.symm]
  · have hne : (Finsupp.single (⟨1, y⟩ : Var3 X) 1 + Finsupp.single ⟨2, z⟩ 1) ≠ 0 := fun h => by
      have := congrArg (fun f => f ⟨1, y⟩) h; simp at this
    rw [m2, MvPolynomial.coeff_C]; simp [hne.symm]
  · have hne : (Finsupp.single (⟨0, idx 0⟩ : Var3 X) 1 + Finsupp.single ⟨1, idx 1⟩ 1 +
        Finsupp.single ⟨2, idx 2⟩ 1) ≠ 0 := fun h => by
      have := congrArg (fun f => f ⟨0, idx 0⟩) h; simp at this
    rw [m3, MvPolynomial.coeff_C]; simp [hne.symm]

private theorem inBasis_X (B : BilinBasis F X) (v : Var3 X) :
    InBasis B (MvPolynomial.X v) := by
  classical
  have hne2 : ∀ {i j : Fin 3} (x : X i) (y : X j),
      Finsupp.single v 1 ≠ Finsupp.single (⟨i, x⟩ : Var3 X) 1 + Finsupp.single ⟨j, y⟩ 1 := by
    intro i j x y h
    have hsum := congrArg (fun f : Var3 X →₀ ℕ => f.sum fun _ k => k) h
    have hv : (Finsupp.single v (1 : ℕ)).sum (fun _ k => k) = 1 := by simp
    have h2 : (Finsupp.single (⟨i, x⟩ : Var3 X) 1 +
        Finsupp.single (⟨j, y⟩ : Var3 X) 1).sum (fun _ k => k) = 2 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]; simp
    rw [hv, h2] at hsum; omega
  have hne3 : ∀ (idx : ∀ i : Fin 3, X i),
      Finsupp.single v 1 ≠ Finsupp.single (⟨0, idx 0⟩ : Var3 X) 1 +
        Finsupp.single ⟨1, idx 1⟩ 1 + Finsupp.single ⟨2, idx 2⟩ 1 := by
    intro idx h
    have hsum := congrArg (fun f : Var3 X →₀ ℕ => f.sum fun _ k => k) h
    have hv : (Finsupp.single v (1 : ℕ)).sum (fun _ k => k) = 1 := by simp
    have h3 : (Finsupp.single (⟨0, idx 0⟩ : Var3 X) 1 + Finsupp.single (⟨1, idx 1⟩ : Var3 X) 1 +
        Finsupp.single (⟨2, idx 2⟩ : Var3 X) 1).sum (fun _ k => k) = 3 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]; simp
    rw [hv, h3] at hsum; omega
  refine ⟨⟨0, fun x y => ?_⟩, ⟨0, fun x z => ?_⟩, ⟨0, fun y z => ?_⟩,
    ⟨0, 0, 0, fun idx => ?_⟩⟩
  · rw [m2, MvPolynomial.X, MvPolynomial.coeff_monomial]; simp [hne2 x y]
  · rw [m2, MvPolynomial.X, MvPolynomial.coeff_monomial]; simp [hne2 x z]
  · rw [m2, MvPolynomial.X, MvPolynomial.coeff_monomial]; simp [hne2 y z]
  · rw [m3, MvPolynomial.X, MvPolynomial.coeff_monomial]; simp [hne3 idx]

private theorem inBasis_smul {B : BilinBasis F X} {P : MvPolynomial (Var3 X) F}
    (hP : InBasis B P) (a : F) : InBasis B (MvPolynomial.C a * P) := by
  rcases hP with ⟨⟨c01, h01⟩, ⟨c02, h02⟩, ⟨c12, h12⟩, ⟨w01, w02, w12, h3⟩⟩
  refine ⟨⟨fun r => a * c01 r, fun x y => ?_⟩,
    ⟨fun r => a * c02 r, fun x z => ?_⟩,
    ⟨fun r => a * c12 r, fun y z => ?_⟩,
    ⟨fun r z => a * w01 r z, fun r y => a * w02 r y, fun r x => a * w12 r x, fun idx => ?_⟩⟩
  · rw [m2, MvPolynomial.coeff_C_mul]
    change a * m2 P 0 1 x y = _
    rw [h01, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
  · rw [m2, MvPolynomial.coeff_C_mul]
    change a * m2 P 0 2 x z = _
    rw [h02, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
  · rw [m2, MvPolynomial.coeff_C_mul]
    change a * m2 P 1 2 y z = _
    rw [h12, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
  · rw [m3, MvPolynomial.coeff_C_mul]
    change a * m3 P idx = _
    rw [h3, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun r _ => by ring
      · exact Finset.sum_congr rfl fun r _ => by ring
    · exact Finset.sum_congr rfl fun r _ => by ring

private theorem inBasis_add {B : BilinBasis F X} {P Q : MvPolynomial (Var3 X) F}
    (hP : InBasis B P) (hQ : InBasis B Q) : InBasis B (P + Q) := by
  rcases hP with ⟨⟨c01, h01⟩, ⟨c02, h02⟩, ⟨c12, h12⟩, ⟨w01, w02, w12, h3⟩⟩
  rcases hQ with ⟨⟨d01, g01⟩, ⟨d02, g02⟩, ⟨d12, g12⟩, ⟨u01, u02, u12, g3⟩⟩
  have hadd : ∀ m : Var3 X →₀ ℕ, (P + Q).coeff m = P.coeff m + Q.coeff m :=
    fun m => map_add (MvPolynomial.coeffAddMonoidHom m) P Q
  refine ⟨⟨fun r => c01 r + d01 r, fun x y => ?_⟩,
    ⟨fun r => c02 r + d02 r, fun x z => ?_⟩,
    ⟨fun r => c12 r + d12 r, fun y z => ?_⟩,
    ⟨fun r z => w01 r z + u01 r z, fun r y => w02 r y + u02 r y,
     fun r x => w12 r x + u12 r x, fun idx => ?_⟩⟩
  · rw [m2, hadd]
    change m2 P 0 1 x y + m2 Q 0 1 x y = _
    rw [h01, g01, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  · rw [m2, hadd]
    change m2 P 0 2 x z + m2 Q 0 2 x z = _
    rw [h02, g02, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  · rw [m2, hadd]
    change m2 P 1 2 y z + m2 Q 1 2 y z = _
    rw [h12, g12, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  · rw [m3, hadd]
    change m3 P idx + m3 Q idx = _
    rw [h3, g3]
    have s1 : (∑ r, (B.l01 r).1 (idx 0) * (B.l01 r).2 (idx 1) * (w01 r (idx 2) + u01 r (idx 2))) =
        (∑ r, (B.l01 r).1 (idx 0) * (B.l01 r).2 (idx 1) * w01 r (idx 2)) +
        (∑ r, (B.l01 r).1 (idx 0) * (B.l01 r).2 (idx 1) * u01 r (idx 2)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
    have s2 : (∑ r, (B.l02 r).1 (idx 0) * (w02 r (idx 1) + u02 r (idx 1)) * (B.l02 r).2 (idx 2)) =
        (∑ r, (B.l02 r).1 (idx 0) * w02 r (idx 1) * (B.l02 r).2 (idx 2)) +
        (∑ r, (B.l02 r).1 (idx 0) * u02 r (idx 1) * (B.l02 r).2 (idx 2)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
    have s3 : (∑ r, (w12 r (idx 0) + u12 r (idx 0)) * (B.l12 r).1 (idx 1) * (B.l12 r).2 (idx 2)) =
        (∑ r, w12 r (idx 0) * (B.l12 r).1 (idx 1) * (B.l12 r).2 (idx 2)) +
        (∑ r, u12 r (idx 0) * (B.l12 r).1 (idx 1) * (B.l12 r).2 (idx 2)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
    rw [s1, s2, s3]; ring

private noncomputable def extendBasis (B : BilinBasis F X)
    (P Q : MvPolynomial (Var3 X) F) : BilinBasis F X where
  n01 := B.n01 + 2
  l01 := fun r =>
    if h : r.1 < B.n01 then B.l01 ⟨r.1, h⟩
    else if r.1 = B.n01 then (m1 P 0, m1 Q 1) else (m1 Q 0, m1 P 1)
  n02 := B.n02 + 2
  l02 := fun r =>
    if h : r.1 < B.n02 then B.l02 ⟨r.1, h⟩
    else if r.1 = B.n02 then (m1 P 0, m1 Q 2) else (m1 Q 0, m1 P 2)
  n12 := B.n12 + 2
  l12 := fun r =>
    if h : r.1 < B.n12 then B.l12 ⟨r.1, h⟩
    else if r.1 = B.n12 then (m1 P 1, m1 Q 2) else (m1 Q 1, m1 P 2)

private theorem sum_fin_add_two {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (n + 2) → M) :
    ∑ r : Fin (n + 2), f r =
      (∑ r : Fin n, f ⟨r.1, by omega⟩) + f ⟨n, by omega⟩ + f ⟨n + 1, by omega⟩ := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rfl

private theorem inBasis_extend_old {B : BilinBasis F X}
    {P Q R : MvPolynomial (Var3 X) F} (hR : InBasis B R) :
    InBasis (extendBasis B P Q) R := by
  rcases hR with ⟨⟨c01, h01⟩, ⟨c02, h02⟩, ⟨c12, h12⟩, ⟨w01, w02, w12, h3⟩⟩
  refine ⟨⟨fun r => if h : r.1 < B.n01 then c01 ⟨r.1, h⟩ else 0, fun x y => ?_⟩,
    ⟨fun r => if h : r.1 < B.n02 then c02 ⟨r.1, h⟩ else 0, fun x z => ?_⟩,
    ⟨fun r => if h : r.1 < B.n12 then c12 ⟨r.1, h⟩ else 0, fun y z => ?_⟩,
    ⟨fun r z => if h : r.1 < B.n01 then w01 ⟨r.1, h⟩ z else 0,
     fun r y => if h : r.1 < B.n02 then w02 ⟨r.1, h⟩ y else 0,
     fun r x => if h : r.1 < B.n12 then w12 ⟨r.1, h⟩ x else 0, fun idx => ?_⟩⟩
  · unfold extendBasis; rw [sum_fin_add_two]; simp [h01]
  · unfold extendBasis; rw [sum_fin_add_two]; simp [h02]
  · unfold extendBasis; rw [sum_fin_add_two]; simp [h12]
  · unfold extendBasis; rw [sum_fin_add_two, sum_fin_add_two, sum_fin_add_two]; simp [h3]

private theorem inBasis_extend_mul {B : BilinBasis F X}
    {P Q : MvPolynomial (Var3 X) F} (hP : InBasis B P) (hQ : InBasis B Q) :
    InBasis (extendBasis B P Q) (P * Q) := by
  rcases hP with ⟨⟨c01, h01⟩, ⟨c02, h02⟩, ⟨c12, h12⟩, ⟨w01, w02, w12, h3⟩⟩
  rcases hQ with ⟨⟨d01, g01⟩, ⟨d02, g02⟩, ⟨d12, g12⟩, ⟨u01, u02, u12, g3⟩⟩
  refine ⟨⟨fun r => if h : r.1 < B.n01 then m0 P * d01 ⟨r.1, h⟩ + m0 Q * c01 ⟨r.1, h⟩ else 1,
      fun x y => ?_⟩,
    ⟨fun r => if h : r.1 < B.n02 then m0 P * d02 ⟨r.1, h⟩ + m0 Q * c02 ⟨r.1, h⟩ else 1,
      fun x z => ?_⟩,
    ⟨fun r => if h : r.1 < B.n12 then m0 P * d12 ⟨r.1, h⟩ + m0 Q * c12 ⟨r.1, h⟩ else 1,
      fun y z => ?_⟩,
    ⟨fun r z => if h : r.1 < B.n01 then
        m0 P * u01 ⟨r.1, h⟩ z + m0 Q * w01 ⟨r.1, h⟩ z +
          m1 P 2 z * d01 ⟨r.1, h⟩ + m1 Q 2 z * c01 ⟨r.1, h⟩ else 0,
     fun r y => if h : r.1 < B.n02 then
        m0 P * u02 ⟨r.1, h⟩ y + m0 Q * w02 ⟨r.1, h⟩ y +
          m1 P 1 y * d02 ⟨r.1, h⟩ + m1 Q 1 y * c02 ⟨r.1, h⟩ else 0,
     fun r x => if h : r.1 < B.n12 then
        m0 P * u12 ⟨r.1, h⟩ x + m0 Q * w12 ⟨r.1, h⟩ x +
          m1 P 0 x * d12 ⟨r.1, h⟩ + m1 Q 0 x * c12 ⟨r.1, h⟩ else 0,
     fun idx => ?_⟩⟩
  · have hne : (⟨0, x⟩ : Var3 X) ≠ ⟨1, y⟩ := by intro h; cases h
    unfold extendBasis
    rw [m2, coeff_mul_pair_one P Q hne, sum_fin_add_two]
    simp only [Fin.is_lt, ↓reduceDIte, lt_self_iff_false, ↓reduceIte,
      Nat.not_lt.mpr (Nat.le_succ _), Nat.succ_ne_self, one_mul, m0, m1]
    change m0 P * m2 Q 0 1 x y + m2 P 0 1 x y * m0 Q +
        m1 P 0 x * m1 Q 1 y + m1 P 1 y * m1 Q 0 x = _
    rw [h01, g01, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    have hsum : (∑ r : Fin B.n01,
        (m0 P * (d01 r * (B.l01 r).1 x * (B.l01 r).2 y) +
          c01 r * (B.l01 r).1 x * (B.l01 r).2 y * m0 Q)) =
        ∑ r : Fin B.n01, (m0 P * d01 r + m0 Q * c01 r) * (B.l01 r).1 x * (B.l01 r).2 y :=
      Finset.sum_congr rfl fun r _ => by ring
    rw [hsum]; simp only [Fin.eta, m0, m1]; ring
  · have hne : (⟨0, x⟩ : Var3 X) ≠ ⟨2, z⟩ := by intro h; cases h
    unfold extendBasis
    rw [m2, coeff_mul_pair_one P Q hne, sum_fin_add_two]
    simp only [Fin.is_lt, ↓reduceDIte, lt_self_iff_false, ↓reduceIte,
      Nat.not_lt.mpr (Nat.le_succ _), Nat.succ_ne_self, one_mul, m0, m1]
    change m0 P * m2 Q 0 2 x z + m2 P 0 2 x z * m0 Q +
        m1 P 0 x * m1 Q 2 z + m1 P 2 z * m1 Q 0 x = _
    rw [h02, g02, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    have hsum : (∑ r : Fin B.n02,
        (m0 P * (d02 r * (B.l02 r).1 x * (B.l02 r).2 z) +
          c02 r * (B.l02 r).1 x * (B.l02 r).2 z * m0 Q)) =
        ∑ r : Fin B.n02, (m0 P * d02 r + m0 Q * c02 r) * (B.l02 r).1 x * (B.l02 r).2 z :=
      Finset.sum_congr rfl fun r _ => by ring
    rw [hsum]; simp only [Fin.eta, m0, m1]; ring
  · have hne : (⟨1, y⟩ : Var3 X) ≠ ⟨2, z⟩ := by intro h; cases h
    unfold extendBasis
    rw [m2, coeff_mul_pair_one P Q hne, sum_fin_add_two]
    simp only [Fin.is_lt, ↓reduceDIte, lt_self_iff_false, ↓reduceIte,
      Nat.not_lt.mpr (Nat.le_succ _), Nat.succ_ne_self, one_mul, m0, m1]
    change m0 P * m2 Q 1 2 y z + m2 P 1 2 y z * m0 Q +
        m1 P 1 y * m1 Q 2 z + m1 P 2 z * m1 Q 1 y = _
    rw [h12, g12, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    have hsum : (∑ r : Fin B.n12,
        (m0 P * (d12 r * (B.l12 r).1 y * (B.l12 r).2 z) +
          c12 r * (B.l12 r).1 y * (B.l12 r).2 z * m0 Q)) =
        ∑ r : Fin B.n12, (m0 P * d12 r + m0 Q * c12 r) * (B.l12 r).1 y * (B.l12 r).2 z :=
      Finset.sum_congr rfl fun r _ => by ring
    rw [hsum]; simp only [Fin.eta, m0, m1]; ring
  · have h01ne : (⟨0, idx 0⟩ : Var3 X) ≠ ⟨1, idx 1⟩ := by intro h; cases h
    have h02ne : (⟨0, idx 0⟩ : Var3 X) ≠ ⟨2, idx 2⟩ := by intro h; cases h
    have h12ne : (⟨1, idx 1⟩ : Var3 X) ≠ ⟨2, idx 2⟩ := by intro h; cases h
    unfold extendBasis
    rw [m3, coeff_mul_triple_one P Q h01ne h02ne h12ne]
    rw [sum_fin_add_two, sum_fin_add_two, sum_fin_add_two]
    simp only [Fin.is_lt, ↓reduceDIte, lt_self_iff_false,
      Nat.not_lt.mpr (Nat.le_succ _), mul_zero, zero_mul, add_zero]
    change m0 P * m3 Q idx + m3 P idx * m0 Q +
        m1 P 0 (idx 0) * m2 Q 1 2 (idx 1) (idx 2) +
        m2 P 1 2 (idx 1) (idx 2) * m1 Q 0 (idx 0) +
        m1 P 1 (idx 1) * m2 Q 0 2 (idx 0) (idx 2) +
        m2 P 0 2 (idx 0) (idx 2) * m1 Q 1 (idx 1) +
        m1 P 2 (idx 2) * m2 Q 0 1 (idx 0) (idx 1) +
        m2 P 0 1 (idx 0) (idx 1) * m1 Q 2 (idx 2) = _
    rw [h3, g3, h01, g01, h02, g02, h12, g12]
    have s1 : (∑ r : Fin B.n01, (B.l01 r).1 (idx 0) * (B.l01 r).2 (idx 1) *
        (m0 P * u01 r (idx 2) + m0 Q * w01 r (idx 2) +
          m1 P 2 (idx 2) * d01 r + m1 Q 2 (idx 2) * c01 r)) =
        m0 P * (∑ r, (B.l01 r).1 (idx 0) * (B.l01 r).2 (idx 1) * u01 r (idx 2)) +
        (∑ r, (B.l01 r).1 (idx 0) * (B.l01 r).2 (idx 1) * w01 r (idx 2)) * m0 Q +
        m1 P 2 (idx 2) * (∑ r, d01 r * (B.l01 r).1 (idx 0) * (B.l01 r).2 (idx 1)) +
        (∑ r, c01 r * (B.l01 r).1 (idx 0) * (B.l01 r).2 (idx 1)) * m1 Q 2 (idx 2) := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    have s2 : (∑ r : Fin B.n02, (B.l02 r).1 (idx 0) *
        (m0 P * u02 r (idx 1) + m0 Q * w02 r (idx 1) +
          m1 P 1 (idx 1) * d02 r + m1 Q 1 (idx 1) * c02 r) * (B.l02 r).2 (idx 2)) =
        m0 P * (∑ r, (B.l02 r).1 (idx 0) * u02 r (idx 1) * (B.l02 r).2 (idx 2)) +
        (∑ r, (B.l02 r).1 (idx 0) * w02 r (idx 1) * (B.l02 r).2 (idx 2)) * m0 Q +
        m1 P 1 (idx 1) * (∑ r, d02 r * (B.l02 r).1 (idx 0) * (B.l02 r).2 (idx 2)) +
        (∑ r, c02 r * (B.l02 r).1 (idx 0) * (B.l02 r).2 (idx 2)) * m1 Q 1 (idx 1) := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    have s3 : (∑ r : Fin B.n12,
        (m0 P * u12 r (idx 0) + m0 Q * w12 r (idx 0) +
          m1 P 0 (idx 0) * d12 r + m1 Q 0 (idx 0) * c12 r) *
          (B.l12 r).1 (idx 1) * (B.l12 r).2 (idx 2)) =
        m0 P * (∑ r, u12 r (idx 0) * (B.l12 r).1 (idx 1) * (B.l12 r).2 (idx 2)) +
        (∑ r, w12 r (idx 0) * (B.l12 r).1 (idx 1) * (B.l12 r).2 (idx 2)) * m0 Q +
        m1 P 0 (idx 0) * (∑ r, d12 r * (B.l12 r).1 (idx 1) * (B.l12 r).2 (idx 2)) +
        (∑ r, c12 r * (B.l12 r).1 (idx 1) * (B.l12 r).2 (idx 2)) * m1 Q 0 (idx 0) := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [s1, s2, s3]; ring

private theorem inBasis_list_sum {B : BilinBasis F X}
    (L : List (F × MvPolynomial (Var3 X) F)) (hL : ∀ p ∈ L, InBasis B p.2) :
    InBasis B ((L.map fun p => MvPolynomial.C p.1 * p.2).sum) := by
  induction L with
  | nil => simpa using inBasis_const B (0 : F)
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact inBasis_add (inBasis_smul (hL hd (List.mem_cons_self ..)) hd.1)
      (ih fun p hp => hL p (List.mem_cons_of_mem _ hp))

private theorem exists_extend_list_prod (B : BilinBasis F X)
    (L : List (F × MvPolynomial (Var3 X) F))
    (hAll : ∀ P, InBasis B P → True) :
    ∃ B' : BilinBasis F X,
      B'.n01 = B.n01 + 2 * L.length ∧
      B'.n02 = B.n02 + 2 * L.length ∧
      B'.n12 = B.n12 + 2 * L.length ∧
      (∀ R, InBasis B R → InBasis B' R) ∧
      ((∀ p ∈ L, InBasis B p.2) →
        InBasis B' ((L.map fun p => MvPolynomial.C p.1 * p.2).prod)) := by
  induction L generalizing B with
  | nil =>
    exact ⟨B, by simp, by simp, by simp, fun _ h => h, fun _ => by simpa using inBasis_const B 1⟩
  | cons hd tl ih =>
    obtain ⟨B1, h1, h2, h3, hOld1, hProd1⟩ := ih B hAll
    let B2 := extendBasis B1 (MvPolynomial.C hd.1 * hd.2)
      ((tl.map fun p => MvPolynomial.C p.1 * p.2).prod)
    refine ⟨B2, by simp [B2, extendBasis, h1]; omega,
      by simp [B2, extendBasis, h2]; omega,
      by simp [B2, extendBasis, h3]; omega,
      fun R hR => inBasis_extend_old (hOld1 R hR), fun hL => ?_⟩
    simp only [List.map_cons, List.prod_cons]
    have hhd : InBasis B1 (MvPolynomial.C hd.1 * hd.2) :=
      hOld1 _ (inBasis_smul (hL hd (List.mem_cons_self ..)) hd.1)
    have htl : InBasis B1 ((tl.map fun p => MvPolynomial.C p.1 * p.2).prod) :=
      hProd1 fun p hp => hL p (List.mem_cons_of_mem _ hp)
    exact inBasis_extend_mul hhd htl

/-- **Strassen's 3-tensor rank-circuit inequality**: over any commutative semiring `F`, the tensor
rank of every 3-mode tensor `T` is bounded by `6 · C(T)`. -/
theorem tensorRank_le_six_mul_circuitComplexity [∀ i, Fintype (X i)]
    (T : Tensor F X) :
    tensorRank T ≤ 6 * circuitComplexity T := by
  classical
  obtain ⟨C, hEval, hSize⟩ := exists_opt_arithCircuit T.toMvPolynomial
  have hInv : ∀ k : ℕ, k ≤ C.numGates →
      ∃ B : BilinBasis F X,
        B.n01 ≤ 2 * (∑ g : Fin C.numGates, if g.1 < k then (C.gates g).wireCount else 0) ∧
        B.n02 ≤ 2 * (∑ g : Fin C.numGates, if g.1 < k then (C.gates g).wireCount else 0) ∧
        B.n12 ≤ 2 * (∑ g : Fin C.numGates, if g.1 < k then (C.gates g).wireCount else 0) ∧
        ∀ g : Fin C.numGates, g.1 < k → InBasis B (C.evalGate g) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨⟨0, Fin.elim0, 0, Fin.elim0, 0, Fin.elim0⟩, by simp, by simp, by simp,
        fun _ hg => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨B, h01, h02, h12, hprev⟩ := ih (by omega)
      let gk : Fin C.numGates := ⟨k, hk⟩
      have hsum_succ :
          (∑ g : Fin C.numGates, if g.1 < k + 1 then (C.gates g).wireCount else 0) =
          (∑ g : Fin C.numGates, if g.1 < k then (C.gates g).wireCount else 0) +
            (C.gates gk).wireCount := by
        have hpt : ∀ g : Fin C.numGates,
            (if g.1 < k + 1 then (C.gates g).wireCount else 0) =
            (if g.1 < k then (C.gates g).wireCount else 0) +
              (if g = gk then (C.gates g).wireCount else 0) := by
          intro g
          by_cases h1 : g.1 < k
          · have hne : g ≠ gk := fun h => by subst h; dsimp [gk] at h1; omega
            have h2 : g.1 < k + 1 := by omega
            simp [h1, h2, hne]
          · by_cases heq : g = gk
            · subst heq; simp [gk]
            · have hne : g.1 ≠ k := fun h => heq (Fin.ext h)
              have h2 : ¬ g.1 < k + 1 := by omega
              simp [h1, h2, heq]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      cases hgk : C.gates gk with
      | const a =>
        refine ⟨B, by rw [hsum_succ]; omega, by rw [hsum_succ]; omega,
          by rw [hsum_succ]; omega, fun g hg => ?_⟩
        by_cases hlt : g.1 < k
        · exact hprev g hlt
        · have heq : g = gk := Fin.ext (show g.1 = gk.1 by dsimp [gk]; omega)
          subst heq; rw [C.evalGate_const gk hgk]; exact inBasis_const B a
      | input v =>
        refine ⟨B, by rw [hsum_succ]; omega, by rw [hsum_succ]; omega,
          by rw [hsum_succ]; omega, fun g hg => ?_⟩
        by_cases hlt : g.1 < k
        · exact hprev g hlt
        · have heq : g = gk := Fin.ext (show g.1 = gk.1 by dsimp [gk]; omega)
          subst heq; rw [C.evalGate_input gk hgk]; exact inBasis_X B v
      | add ws =>
        refine ⟨B, by rw [hsum_succ]; omega, by rw [hsum_succ]; omega,
          by rw [hsum_succ]; omega, fun g hg => ?_⟩
        by_cases hlt : g.1 < k
        · exact hprev g hlt
        · have heq : g = gk := Fin.ext (show g.1 = gk.1 by dsimp [gk]; omega)
          subst heq; rw [C.evalGate_add gk hgk]
          have hlist := inBasis_list_sum
            (ws.map fun w => (w.2, C.evalGate ⟨w.1.1, Nat.lt_trans w.1.2 gk.2⟩))
            (by intro p hp; rcases List.mem_map.mp hp with ⟨w, _, rfl⟩
                exact hprev ⟨w.1.1, Nat.lt_trans w.1.2 gk.2⟩ w.1.2)
          simpa [List.map_map, Function.comp_def] using hlist
      | mul ws =>
        let L := ws.map fun w => (w.2, C.evalGate ⟨w.1.1, Nat.lt_trans w.1.2 gk.2⟩)
        obtain ⟨B', hn01, hn02, hn12, hOld, hProd⟩ :=
          exists_extend_list_prod B L (fun _ _ => trivial)
        have hlen : L.length = (C.gates gk).wireCount := by simp [L, hgk]
        refine ⟨B', by rw [hsum_succ, hn01, hlen]; omega,
          by rw [hsum_succ, hn02, hlen]; omega,
          by rw [hsum_succ, hn12, hlen]; omega, fun g hg => ?_⟩
        by_cases hlt : g.1 < k
        · exact hOld _ (hprev g hlt)
        · have heq : g = gk := Fin.ext (show g.1 = gk.1 by dsimp [gk]; omega)
          subst heq; rw [C.evalGate_mul gk hgk]
          have hmem : ∀ p ∈ L, InBasis B p.2 := by
            intro p hp
            rcases List.mem_map.mp hp with ⟨w, _, rfl⟩
            exact hprev ⟨w.1.1, Nat.lt_trans w.1.2 gk.2⟩ w.1.2
          simpa [L, List.map_map, Function.comp_def] using hProd hmem
  obtain ⟨B, h01, h02, h12, hAll⟩ := hInv C.numGates le_rfl
  have hSumSize : (∑ g : Fin C.numGates, if g.1 < C.numGates then (C.gates g).wireCount else 0) =
      C.size := by
    simp [ArithCircuit.size_eq_sum]
  rw [hSumSize] at h01 h02 h12
  have hOut := hAll C.output C.output.2
  rw [show C.evalGate C.output = T.toMvPolynomial from hEval] at hOut
  rcases hOut with ⟨_, _, _, w01, w02, w12, h3⟩
  have hm3_eq : ∀ idx : ∀ i : Fin 3, X i, m3 T.toMvPolynomial idx = T idx := by
    intro idx
    have hm : setMultilinearMonomial idx =
        Finsupp.single (⟨0, idx 0⟩ : Var3 X) 1 + Finsupp.single ⟨1, idx 1⟩ 1 +
          Finsupp.single ⟨2, idx 2⟩ 1 := by
      simp [setMultilinearMonomial_eq_sum, Fin.sum_univ_three]
    rw [m3, ← hm]
    exact T.coeff_toMvPolynomial idx
  have hRank : HasRankLe T (B.n01 + B.n02 + B.n12) := by
    let v : Fin (B.n01 + B.n02 + B.n12) → ∀ i : Fin 3, X i → F := fun r i =>
      if h1 : r.1 < B.n01 then
        match i with
        | 0 => (B.l01 ⟨r.1, h1⟩).1
        | 1 => (B.l01 ⟨r.1, h1⟩).2
        | 2 => w01 ⟨r.1, h1⟩
      else if h2 : r.1 < B.n01 + B.n02 then
        match i with
        | 0 => (B.l02 ⟨r.1 - B.n01, by omega⟩).1
        | 1 => w02 ⟨r.1 - B.n01, by omega⟩
        | 2 => (B.l02 ⟨r.1 - B.n01, by omega⟩).2
      else
        match i with
        | 0 => w12 ⟨r.1 - (B.n01 + B.n02), by omega⟩
        | 1 => (B.l12 ⟨r.1 - (B.n01 + B.n02), by omega⟩).1
        | 2 => (B.l12 ⟨r.1 - (B.n01 + B.n02), by omega⟩).2
    refine ⟨fun _ => 1, v, ?_⟩
    funext idx
    rw [← hm3_eq idx, h3 idx]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, Tensor.rankOne_apply,
      Fin.prod_univ_three]
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_
        simp [v]
      · refine Finset.sum_congr rfl fun r _ => ?_
        have hn1 : ¬ B.n01 + r.1 < B.n01 := by omega
        have hn2 : B.n01 + r.1 < B.n01 + B.n02 := by omega
        simp [v, hn1, hn2]
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hn1 : ¬ B.n01 + B.n02 + r.1 < B.n01 := by omega
      have hn2 : ¬ B.n01 + B.n02 + r.1 < B.n01 + B.n02 := by omega
      simp [v, hn1, hn2]
  have hle := tensorRank_le_of_hasRankLe hRank
  have hC : C.size = circuitComplexity T := hSize
  omega

end Strassen3Tensor

/-! ### Submultiplicativity and exact matching circuit bounds -/

/-- Submultiplicativity of arithmetic circuit complexity on `d`-mode tensors over `F`. -/
@[expose] def IsSubmultOn (F : Type*) [CommSemiring F] (d : ℕ) : Prop :=
  ∀ {X Y : Fin d → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    (T : Tensor F X) (U : Tensor F Y),
    circuitComplexity (T.kron U) ≤ circuitComplexity T * circuitComplexity U

/-- Transfer `IsSubmultOn F d` to tensors indexed by any finite type `V` of cardinality `d`. -/
theorem isSubmult_of_card_eq {F : Type*} [CommSemiring F] {d : ℕ}
    (hSub : IsSubmultOn F d) {V : Type} [Fintype V] [DecidableEq V] (hV : Fintype.card V = d)
    {X Y : V → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (T : Tensor F X) (U : Tensor F Y) :
    circuitComplexity (T.kron U) ≤ circuitComplexity T * circuitComplexity U := by
  classical
  let e : V ≃ Fin d := Fintype.equivFinOfCardEq hV
  let fX : ∀ v : V, X v ≃ X (e.symm (e v)) :=
    fun v => Equiv.cast (congrArg X (e.symm_apply_apply v).symm)
  let fY : ∀ v : V, Y v ≃ Y (e.symm (e v)) :=
    fun v => Equiv.cast (congrArg Y (e.symm_apply_apply v).symm)
  let T' : Tensor F (fun i => X (e.symm i)) := fun a => T (fun v => (fX v).symm (a (e v)))
  let U' : Tensor F (fun i => Y (e.symm i)) := fun b => U (fun v => (fY v).symm (b (e v)))
  have hT : IsEquiv T' T := ⟨e, fX, fun _ => rfl⟩
  have hU : IsEquiv U' U := ⟨e, fY, fun _ => rfl⟩
  have hTU : IsEquiv (T'.kron U') (T.kron U) :=
    ⟨e, fun v => Equiv.prodCongr (fX v) (fY v), fun _ => rfl⟩
  rw [← circuitComplexity_eq_of_isEquiv hTU, ← circuitComplexity_eq_of_isEquiv hT,
    ← circuitComplexity_eq_of_isEquiv hU]
  exact hSub T' U'

/-- A loopless multigraph is a simple matching if every vertex has degree at most `1`. -/
@[expose] def FinMultigraph.IsSimpleMatching {V E : Type*} [DecidableEq V] [Fintype E]
    (M : FinMultigraph V E) : Prop :=
  ∀ x : V, Fintype.card (M.Incident x) ≤ 1

/-- Exact circuit bound `C(T_{M, N}) ≤ 2 |V| N` for any simple matching `M` on `V` (`N ≥ 1`),
valid with no constant slack (`lem:submult-general`, `main.tex:994`). -/
theorem circuitComplexity_simpleMatching_le (F : Type*) [CommSemiring F] {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : FinMultigraph V E) (hM : M.IsSimpleMatching) {N : ℕ} (hN : 1 ≤ N) :
    circuitComplexity (graphTensor F M N) ≤ 2 * Fintype.card V * N := by
  classical
  -- Every vertex incident to edge `e` has `e` as its unique incident edge.
  have huniq_u : ∀ (e : E) (e' : M.Incident (M.u e)), e' = M.incU e := by
    intro e e'
    have hcard := hM (M.u e)
    have hle : Fintype.card (M.Incident (M.u e)) ≤ 1 := hcard
    exact (Fintype.card_le_one_iff.mp hle) e' (M.incU e)
  have huniq_v : ∀ (e : E) (e' : M.Incident (M.v e)), e' = M.incV e := by
    intro e e'
    exact (Fintype.card_le_one_iff.mp (hM (M.v e))) e' (M.incV e)
  -- Partition `V` into endpoints of `E` (`2 |E|` vertices) and isolated vertices.
  let isoV := {x : V // IsEmpty (M.Incident x)}
  let ePart : (E × Bool) ⊕ isoV ≃ V :=
    { toFun := fun s => match s with
        | .inl (e, false) => M.u e
        | .inl (e, true) => M.v e
        | .inr ⟨x, _⟩ => x
      invFun := fun x =>
        if h : Nonempty (M.Incident x) then
          let e := Classical.choice h
          if M.u e.1 = x then .inl (e.1, false) else .inl (e.1, true)
        else .inr ⟨x, not_nonempty_iff.mp h⟩
      left_inv := fun s => by
        rcases s with ⟨e, b⟩ | ⟨x, hx⟩
        · cases b
          · have hne : Nonempty (M.Incident (M.u e)) := ⟨M.incU e⟩
            simp only [hne, ↓reduceDIte]
            have hch : Classical.choice hne = M.incU e := huniq_u e _
            rw [hch]; simp [FinMultigraph.incU_eq]
          · have hne : Nonempty (M.Incident (M.v e)) := ⟨M.incV e⟩
            simp only [hne, ↓reduceDIte]
            have hch : Classical.choice hne = M.incV e := huniq_v e _
            rw [hch]; simp [FinMultigraph.incV_eq, M.loopless e]
        · have hnot : ¬ Nonempty (M.Incident x) := not_nonempty_iff.mpr hx
          simp [hnot]
      right_inv := fun x => by
        by_cases h : Nonempty (M.Incident x)
        · simp only [h, ↓reduceDIte]
          split_ifs with hu
          · exact hu
          · exact (Classical.choice h).2.resolve_left hu
        · simp [h] }
  have hcard_eq : 2 * Fintype.card E + Fintype.card isoV = Fintype.card V := by
    have hc := Fintype.card_congr ePart
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool] at hc
    omega
  let varU (e : E) (a : Fin N) : Σ x : V, M.Incident x → Fin N := ⟨M.u e, fun _ => a⟩
  let varV (e : E) (a : Fin N) : Σ x : V, M.Incident x → Fin N := ⟨M.v e, fun _ => a⟩
  let varIso (x : isoV) : Σ y : V, M.Incident y → Fin N := ⟨x.1, fun e => x.2.elim e⟩
  have hpoly : (graphTensor F M N).toMvPolynomial =
      (∏ e : E, ∑ a : Fin N, (MvPolynomial.X (R := F) (varU e a) *
        MvPolynomial.X (R := F) (varV e a))) *
      (∏ x : isoV, MvPolynomial.X (R := F) (varIso x)) := by
    rw [toMvPolynomial_graphTensor, Fintype.prod_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.refl (E → Fin N)) _ _ fun f => ?_
    let g : V → MvPolynomial (Σ x : V, M.Incident x → Fin N) F :=
      fun x => MvPolynomial.X ⟨x, fun e => f e.1⟩
    have hpe : (∏ x : V, g x) = ∏ s : (E × Bool) ⊕ isoV, g (ePart s) :=
      (Fintype.prod_equiv ePart (fun s => g (ePart s)) g (fun _ => rfl)).symm
    have hlhs : (∏ x : V, g x) =
        (∏ e : E, MvPolynomial.X (R := F) (varU e (f e)) *
          MvPolynomial.X (R := F) (varV e (f e))) *
        (∏ x : isoV, MvPolynomial.X (R := F) (varIso x)) := by
      rw [hpe, Fintype.prod_sum_type, Fintype.prod_prod_type]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun e _ => ?_
        rw [Fintype.prod_bool, mul_comm]
        refine congrArg₂ (· * ·) ?_ ?_
        · dsimp only [g, ePart, varU]
          exact congrArg (MvPolynomial.X (R := F))
            (Sigma.ext rfl (heq_of_eq (funext fun e' => by rw [huniq_u e e']; rfl)))
        · dsimp only [g, ePart, varV]
          exact congrArg (MvPolynomial.X (R := F))
            (Sigma.ext rfl (heq_of_eq (funext fun e' => by rw [huniq_v e e']; rfl)))
      · refine Finset.prod_congr rfl fun x _ => ?_
        dsimp only [g, ePart, varIso]
        exact congrArg (MvPolynomial.X (R := F))
          (Sigma.ext rfl (heq_of_eq (funext fun e' => x.2.elim e')))
    exact hlhs
  let k := Fintype.card E
  let r := Fintype.card isoV
  let m := k * N
  let eE : E ≃ Fin k := Fintype.equivFin E
  let eIso : isoV ≃ Fin r := Fintype.equivFin isoV
  let b0 := m
  let b1 := 2 * m
  let b2 := 2 * m + r
  let b3 := 3 * m + r
  let b4 := 3 * m + r + k
  let eEN : E × Fin N ≃ Fin m :=
    (Equiv.prodCongr eE (Equiv.refl (Fin N))).trans finProdFinEquiv
  let C : ArithCircuit F (Σ x : V, M.Incident x → Fin N) :=
    { numGates := b4 + 1
      gates := fun g =>
        if h0 : g.1 < b0 then
          let p := eEN.symm ⟨g.1, h0⟩
          .input (varU p.1 p.2)
        else if h1 : g.1 < b1 then
          let p := eEN.symm ⟨g.1 - b0, by omega⟩
          .input (varV p.1 p.2)
        else if h2 : g.1 < b2 then
          .input (varIso (eIso.symm ⟨g.1 - b1, by omega⟩))
        else if h3 : g.1 < b3 then
          let idx := g.1 - b2
          .mul [(⟨idx, by omega⟩, 1), (⟨b0 + idx, by omega⟩, 1)]
        else if h4 : g.1 < b4 then
          let eIdx := g.1 - b3
          .add ((List.finRange N).map fun a =>
            (⟨b2 + (eEN (eE.symm ⟨eIdx, by omega⟩, a)).1, by omega⟩, 1))
        else
          .mul (((List.finRange k).map fun i => (⟨b3 + i.1, by omega⟩, 1)) ++
            ((List.finRange r).map fun j => (⟨b1 + j.1, by omega⟩, 1)))
      output := ⟨b4, by omega⟩ }
  have hnum : C.numGates = b4 + 1 := rfl
  have hout : C.output.1 = b4 := rfl
  have heval0 : ∀ p : E × Fin N,
      C.evalGate ⟨(eEN p).1, by omega⟩ = MvPolynomial.X (varU p.1 p.2) := by
    intro p
    have hlt : (eEN p).1 < b0 := (eEN p).2
    refine C.evalGate_input ⟨(eEN p).1, by omega⟩ ?_
    simp [C, hlt]
  have heval1 : ∀ p : E × Fin N,
      C.evalGate ⟨b0 + (eEN p).1, by omega⟩ = MvPolynomial.X (varV p.1 p.2) := by
    intro p
    have h0 : ¬ b0 + (eEN p).1 < b0 := by omega
    have h1 : b0 + (eEN p).1 < b1 := by omega
    refine C.evalGate_input ⟨b0 + (eEN p).1, by omega⟩ ?_
    simp only [C, h0, ↓reduceDIte, h1, Nat.add_sub_cancel_left]
    have hfin : (⟨(eEN p).1, by omega⟩ : Fin m) = eEN p := Fin.ext rfl
    rw [hfin, Equiv.symm_apply_apply]
  have heval2 : ∀ j : Fin r,
      C.evalGate ⟨b1 + j.1, by omega⟩ = MvPolynomial.X (varIso (eIso.symm j)) := by
    intro j
    have h0 : ¬ b1 + j.1 < b0 := by omega
    have h1 : ¬ b1 + j.1 < b1 := by omega
    have h2 : b1 + j.1 < b2 := by omega
    refine C.evalGate_input ⟨b1 + j.1, by omega⟩ ?_
    simp [C, h0, h1, h2]
  have heval3 : ∀ p : E × Fin N,
      C.evalGate ⟨b2 + (eEN p).1, by omega⟩ =
        MvPolynomial.X (varU p.1 p.2) * MvPolynomial.X (varV p.1 p.2) := by
    intro p
    have h0 : ¬ b2 + (eEN p).1 < b0 := by omega
    have h1 : ¬ b2 + (eEN p).1 < b1 := by omega
    have h2 : ¬ b2 + (eEN p).1 < b2 := by omega
    have h3 : b2 + (eEN p).1 < b3 := by omega
    have hgate : C.gates ⟨b2 + (eEN p).1, by omega⟩ =
        .mul [(⟨(eEN p).1, by dsimp; omega⟩, 1), (⟨b0 + (eEN p).1, by dsimp; omega⟩, 1)] := by
      simp [C, h0, h1, h2, h3]
    rw [C.evalGate_mul _ hgate]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, map_one, one_mul,
      mul_one]
    rw [heval0 p, heval1 p]
  have heval4 : ∀ i : Fin k,
      C.evalGate ⟨b3 + i.1, by omega⟩ =
        ∑ a : Fin N, MvPolynomial.X (varU (eE.symm i) a) * MvPolynomial.X (varV (eE.symm i) a) := by
    intro i
    have h0 : ¬ b3 + i.1 < b0 := by omega
    have h1 : ¬ b3 + i.1 < b1 := by omega
    have h2 : ¬ b3 + i.1 < b2 := by omega
    have h3 : ¬ b3 + i.1 < b3 := by omega
    have h4 : b3 + i.1 < b4 := by omega
    have hgate : C.gates ⟨b3 + i.1, by omega⟩ =
        .add ((List.finRange N).map fun a =>
          (⟨b2 + (eEN (eE.symm i, a)).1, by dsimp; omega⟩, 1)) := by
      simp [C, h0, h1, h2, h3, h4]
    rw [C.evalGate_add _ hgate]
    simp only [List.map_map, Function.comp_def, map_one, one_mul]
    rw [← Fin.sum_univ_def]
    exact Finset.sum_congr rfl fun a _ => heval3 (eE.symm i, a)
  have hCeval : C.eval = (graphTensor F M N).toMvPolynomial := by
    rw [hpoly, ArithCircuit.eval_eq_evalGate]
    have h0 : ¬ b4 < b0 := by omega
    have h1 : ¬ b4 < b1 := by omega
    have h2 : ¬ b4 < b2 := by omega
    have h3 : ¬ b4 < b3 := by omega
    have hgate : C.gates C.output =
        .mul (((List.finRange k).map fun i => (⟨b3 + i.1, by omega⟩, 1)) ++
          ((List.finRange r).map fun j => (⟨b1 + j.1, by omega⟩, 1))) := by
      simp [C, h0, h1, h2, h3]
    rw [C.evalGate_mul C.output hgate]
    simp only [List.map_append, List.prod_append, List.map_map, Function.comp_def, map_one,
      one_mul]
    congr 1
    · rw [← Fin.prod_univ_def]
      exact Fintype.prod_equiv eE.symm _ _ fun i => heval4 i
    · rw [← Fin.prod_univ_def]
      exact Fintype.prod_equiv eIso.symm _ _ fun j => heval2 j
  have hCsize : C.size ≤ 3 * m + k + r := by
    have hbound : ∀ g : Fin (b4 + 1), (C.gates g).wireCount =
        if g.1 < b2 then 0
        else if g.1 < b3 then 2
        else if g.1 < b4 then N
        else k + r := by
      intro g
      dsimp only [C]
      split_ifs with h0 h1 h2 h3 h4 <;>
        simp [List.length_append, List.length_map, List.length_finRange] <;>
        omega
    rw [ArithCircuit.size_eq_sum]
    simp_rw [hbound]
    have hsplit : (∑ g : Fin (b4 + 1),
        if g.1 < b2 then 0
        else if g.1 < b3 then 2
        else if g.1 < b4 then N
        else k + r) =
        (∑ g : Fin (b4 + 1), if b2 ≤ g.1 ∧ g.1 < b3 then 2 else 0) +
        (∑ g : Fin (b4 + 1), if b3 ≤ g.1 ∧ g.1 < b4 then N else 0) +
        (∑ g : Fin (b4 + 1), if g.1 = b4 then k + r else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs <;> omega
    rw [hsplit]
    have hc1 : (Finset.univ.filter fun g : Fin (b4 + 1) => b2 ≤ g.1 ∧ g.1 < b3).card = m := by
      let e1 : Fin m ≃ {g : Fin (b4 + 1) // b2 ≤ g.1 ∧ g.1 < b3} :=
        { toFun := fun i => ⟨⟨b2 + i.1, by omega⟩, by dsimp; omega, by dsimp; omega⟩
          invFun := fun ⟨g, h1, h2⟩ => ⟨g.1 - b2, by omega⟩
          left_inv := fun i => Fin.ext (by simp)
          right_inv := fun ⟨g, h1, h2⟩ => Subtype.ext (Fin.ext (by dsimp; omega)) }
      rw [← Fintype.card_subtype, ← Fintype.card_congr e1, Fintype.card_fin]
    have hc2 : (Finset.univ.filter fun g : Fin (b4 + 1) => b3 ≤ g.1 ∧ g.1 < b4).card = k := by
      let e2 : Fin k ≃ {g : Fin (b4 + 1) // b3 ≤ g.1 ∧ g.1 < b4} :=
        { toFun := fun i => ⟨⟨b3 + i.1, by omega⟩, by dsimp; omega, by dsimp; omega⟩
          invFun := fun ⟨g, h1, h2⟩ => ⟨g.1 - b3, by omega⟩
          left_inv := fun i => Fin.ext (by simp)
          right_inv := fun ⟨g, h1, h2⟩ => Subtype.ext (Fin.ext (by dsimp; omega)) }
      rw [← Fintype.card_subtype, ← Fintype.card_congr e2, Fintype.card_fin]
    have hc3 : (Finset.univ.filter fun g : Fin (b4 + 1) => g.1 = b4).card = 1 := by
      have hset : (Finset.univ.filter fun g : Fin (b4 + 1) => g.1 = b4) = {⟨b4, by omega⟩} := by
        ext g; simp [Fin.ext_iff]
      rw [hset, Finset.card_singleton]
    have hs1 : (∑ g : Fin (b4 + 1), if b2 ≤ g.1 ∧ g.1 < b3 then 2 else 0) = m * 2 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, hc1]
    have hs2 : (∑ g : Fin (b4 + 1), if b3 ≤ g.1 ∧ g.1 < b4 then N else 0) = k * N := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, hc2]
    have hs3 : (∑ g : Fin (b4 + 1), if g.1 = b4 then k + r else 0) = k + r := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, hc3,
        one_mul]
    rw [hs1, hs2, hs3]
    change m * 2 + m + (k + r) ≤ 3 * m + k + r
    omega
  have hle : circuitComplexity (graphTensor F M N) ≤ 3 * m + k + r :=
    (Nat.sInf_le (s := {s | ∃ C' : ArithCircuit F _, C'.eval = _ ∧ C'.size = s})
      ⟨C, hCeval, rfl⟩).trans hCsize
  have hfin : 3 * m + k + r ≤ 2 * (2 * k + r) * N := by
    change 3 * (k * N) + k + r ≤ 2 * (2 * k + r) * N
    have hkN : k ≤ k * N := Nat.le_mul_of_pos_right k hN
    have hrN : r ≤ 2 * r * N := by nlinarith
    nlinarith
  calc circuitComplexity (graphTensor F M N) ≤ 3 * m + k + r := hle
    _ ≤ 2 * (2 * k + r) * N := hfin
    _ = 2 * Fintype.card V * N := by rw [← hcard_eq]

/-- A multigraph `M` is a matching of edge-multiplicity at most `b` if its edges map onto a
simple matching `S` on the same vertex set with every fiber having cardinality at most `b`. -/
@[expose] def FinMultigraph.IsMultiMatching {V E : Type*} [DecidableEq V] [Fintype E]
    (M : FinMultigraph V E) (b : ℕ) : Prop :=
  ∃ (E₀ : Type) (_ : Fintype E₀) (_ : DecidableEq E₀) (S : FinMultigraph V E₀),
    S.IsSimpleMatching ∧
    ∃ f : E → E₀, (∀ e : E, M.ends e = S.ends (f e)) ∧
      ∀ e₀ : E₀, (Finset.univ.filter fun e => f e = e₀).card ≤ b

/-- Exact circuit bound `C(T_{M, N}) ≤ 2 |V| N^b` for a matching `M` of multiplicity at most `b`. -/
theorem circuitComplexity_multiMatching_le (F : Type*) [CommSemiring F] {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : FinMultigraph V E) {b N : ℕ} (hM : M.IsMultiMatching b) (hN : 1 ≤ N) :
    circuitComplexity (graphTensor F M N) ≤ 2 * Fintype.card V * N ^ b := by
  classical
  rcases hM with ⟨E₀, _, _, S, hS, f, hf_ends, hfib⟩
  have hNb : 1 ≤ N ^ b := one_le_pow₀ hN
  -- Project `T_{S, N^b}` onto `T_{M, N}` via `S.smul b` (`T_{S.smul b, N} ≅ T_{S, N^b}`).
  -- In fact `M` is a subgraph of `S.smul b`!
  have hSub : M.IsSubgraph (S.smul b) := by
    -- Inject each fiber `f⁻¹(e₀)` into `Fin b` since its card is `≤ b`.
    have hInjFib : ∀ e₀ : E₀, ∃ ι : {e : E // f e = e₀} ↪ Fin b, True := fun e₀ => by
      have hc : Fintype.card {e : E // f e = e₀} ≤ b := by
        have hEq : Fintype.card {e : E // f e = e₀} =
            (Finset.univ.filter fun e => f e = e₀).card := Fintype.card_subtype _
        rw [hEq]; exact hfib e₀
      exact ⟨(Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hc), trivial⟩
    choose ι _ using hInjFib
    refine ⟨Equiv.refl V |>.toEmbedding,
      ⟨fun e => (ι (f e) ⟨e, rfl⟩, f e), fun e₁ e₂ h => ?_⟩, fun e => ?_⟩
    · have hf : f e₁ = f e₂ := congrArg Prod.snd h
      have hfst : ι (f e₁) ⟨e₁, rfl⟩ = ι (f e₂) ⟨e₂, rfl⟩ := congrArg Prod.fst h
      have hEq : ∀ (e₀ e₀' : E₀) (he : e₀ = e₀') (h1 : f e₁ = e₀) (h2 : f e₂ = e₀'),
          ι e₀ ⟨e₁, h1⟩ = ι e₀' ⟨e₂, h2⟩ → e₁ = e₂ := by
        rintro e₀ _ rfl h1 h2 h'
        exact congrArg Subtype.val ((ι e₀).injective h')
      exact hEq (f e₁) (f e₂) hf rfl rfl hfst
    · change s(M.u e, M.v e) = s(S.u (f e), S.v (f e))
      exact hf_ends e
  have hproj : IsProjection (graphTensor F M N) (graphTensor F (S.smul b) N) :=
    lem_graph_tensor_subgraph F hSub hN
  have hle1 := circuitComplexity_le_of_isProjection hproj
  have heq := circuitComplexity_eq_of_isEquiv (rem_sum_rule F S b N)
  rw [heq] at hle1
  exact hle1.trans (circuitComplexity_simpleMatching_le F S hS hNb)

/-- Lemma 4.2 (`lem:submult-general`, `main.tex:984-996`): if `G` is a sum of `t ≥ 1` matchings of
edge-multiplicity at most `b` and `C` is submultiplicative on `|V(G)|`-mode tensors, then
`C(T_{G, N}) ≤ 2^t |V(G)|^t N^{t b}`. -/
theorem lem_submult_general (F : Type*) [CommSemiring F] {V : Type} {t : ℕ}
    [Fintype V] [DecidableEq V]
    {E : Fin t → Type} [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (M : ∀ i : Fin t, FinMultigraph V (E i)) {b N : ℕ}
    (ht : 1 ≤ t) (hM : ∀ i, (M i).IsMultiMatching b) (hN : 1 ≤ N)
    (hSub : IsSubmultOn F (Fintype.card V)) :
    circuitComplexity (graphTensor F (FinMultigraph.sum M) N) ≤
      2 ^ t * (Fintype.card V) ^ t * N ^ (t * b) := by
  classical
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht0 : t = 0
    · subst ht0
      have hiso : (FinMultigraph.sum M).IsIso (M 0) :=
        ⟨Equiv.refl V,
          { toFun := fun ⟨i, e⟩ => Fin.eq_zero i ▸ e
            invFun := fun e => ⟨0, e⟩
            left_inv := fun ⟨i, e⟩ => by
              have hi : i = 0 := Fin.eq_zero i
              subst hi; rfl
            right_inv := fun _ => rfl },
          fun ⟨i, e⟩ => by
            have hi : i = 0 := Fin.eq_zero i
            subst hi; rfl⟩
      rw [circuitComplexity_eq_of_isEquiv (lem_graph_tensor_iso F hiso N)]
      simpa using circuitComplexity_multiMatching_le F (M 0) (hM 0) hN
    · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
      let Mrest : ∀ i : Fin t, FinMultigraph V (E i.succ) := fun i => M i.succ
      have hiso : (FinMultigraph.sum M).IsIso ((M 0).add (FinMultigraph.sum Mrest)) :=
        ⟨Equiv.refl V,
          { toFun := fun ⟨i, e⟩ =>
              Fin.cases (motive := fun j => E j → E 0 ⊕ Σ k : Fin t, E k.succ)
                (fun e0 => .inl e0) (fun k ek => .inr ⟨k, ek⟩) i e
            invFun := fun s => match s with
              | .inl e0 => ⟨0, e0⟩
              | .inr ⟨k, ek⟩ => ⟨k.succ, ek⟩
            left_inv := fun ⟨i, e⟩ => by
              cases i using Fin.cases with
              | zero => rfl
              | succ k => rfl
            right_inv := fun s => by cases s <;> rfl },
          fun ⟨i, e⟩ => by
            cases i using Fin.cases with
            | zero => rfl
            | succ k => rfl⟩
      have heq : IsEquiv (graphTensor F (FinMultigraph.sum M) N)
          ((graphTensor F (M 0) N).kron (graphTensor F (FinMultigraph.sum Mrest) N)) :=
        (lem_graph_tensor_iso F hiso N).trans
          (lem_decomp F (M 0) (FinMultigraph.sum Mrest) N).symm
      rw [circuitComplexity_eq_of_isEquiv heq]
      have h1 := isSubmult_of_card_eq hSub rfl
        (graphTensor F (M 0) N) (graphTensor F (FinMultigraph.sum Mrest) N)
      have hM0 := circuitComplexity_multiMatching_le F (M 0) (hM 0) hN
      have hMr := ih Mrest ht1 (fun i => hM i.succ)
      calc circuitComplexity
              ((graphTensor F (M 0) N).kron (graphTensor F (FinMultigraph.sum Mrest) N))
          ≤ circuitComplexity (graphTensor F (M 0) N) *
              circuitComplexity (graphTensor F (FinMultigraph.sum Mrest) N) := h1
        _ ≤ (2 * Fintype.card V * N ^ b) *
              (2 ^ t * (Fintype.card V) ^ t * N ^ (t * b)) := Nat.mul_le_mul hM0 hMr
        _ = 2 ^ (t + 1) * (Fintype.card V) ^ (t + 1) * N ^ ((t + 1) * b) := by
            rw [Nat.add_mul, one_mul, pow_add, pow_succ', pow_succ']; ring

/-! ### Theorem 4.1: submultiplicativity on 4-mode tensors implies `ω = 2` -/

/-- The 4-cycle `C_4` on `Fin 4` as a sum of two edge-disjoint matchings. -/
private def cycle4Match (b : Fin 2) : FinMultigraph (Fin 4) (Fin 2) :=
  match b with
  | 0 => { u := fun e => if e = 0 then 0 else 2
           v := fun e => if e = 0 then 1 else 3
           loopless := fun e => by fin_cases e <;> decide }
  | 1 => { u := fun e => if e = 0 then 1 else 3
           v := fun e => if e = 0 then 2 else 0
           loopless := fun e => by fin_cases e <;> decide }

private theorem cycle4Match_isSimpleMatching (b : Fin 2) :
    (cycle4Match b).IsSimpleMatching := by
  intro x
  fin_cases b <;> fin_cases x <;> decide

private theorem cycle4Match_isMultiMatching (b : Fin 2) :
    (cycle4Match b).IsMultiMatching 1 := by
  refine ⟨Fin 2, inferInstance, inferInstance, cycle4Match b, cycle4Match_isSimpleMatching b,
    id, fun _ => rfl, fun e₀ => ?_⟩
  have h : (Finset.univ.filter fun e : Fin 2 => id e = e₀) = {e₀} := by ext e; simp
  rw [h, Finset.card_singleton]

/-- Subdividing the edge `(0, 2)` of `K_3` produces a graph isomorphic to `C_4 = M_0 + M_1`. -/
private theorem completeGraph3_isTopSubgraph_cycle4 :
    (FinMultigraph.completeGraph 3).IsTopSubgraph (FinMultigraph.sum cycle4Match) := by
  let K3 := FinMultigraph.completeGraph 3
  let e01 : {p : Fin 3 × Fin 3 // p.1 < p.2} := ⟨(0, 1), by decide⟩
  let e02 : {p : Fin 3 × Fin 3 // p.1 < p.2} := ⟨(0, 2), by decide⟩
  let e12 : {p : Fin 3 × Fin 3 // p.1 < p.2} := ⟨(1, 2), by decide⟩
  have hiso : (K3.subdivideOne e02).IsIso (FinMultigraph.sum cycle4Match) := by
    let φ : Option (Fin 3) ≃ Fin 4 :=
      { toFun := fun o => match o with
          | some i => i.castSucc
          | none => 3
        invFun := fun j => if h : j.1 < 3 then some ⟨j.1, h⟩ else none
        left_inv := fun o => by
          cases o with
          | none => decide
          | some i => fin_cases i <;> decide
        right_inv := fun j => by fin_cases j <;> decide }
    let ψ : ({e : {p : Fin 3 × Fin 3 // p.1 < p.2} // e ≠ e02} ⊕ Bool) ≃
        (Σ _ : Fin 2, Fin 2) :=
      { toFun := fun s => match s with
          | .inl ⟨e, _⟩ => if e = e01 then ⟨0, 0⟩ else ⟨1, 0⟩
          | .inr false => ⟨1, 1⟩
          | .inr true => ⟨0, 1⟩
        invFun := fun p => match p with
          | ⟨0, 0⟩ => .inl ⟨e01, by decide⟩
          | ⟨1, 0⟩ => .inl ⟨e12, by decide⟩
          | ⟨1, 1⟩ => .inr false
          | ⟨0, 1⟩ => .inr true
        left_inv := fun s => by
          rcases s with ⟨⟨⟨a, b⟩, hab⟩, hne⟩ | b
          · fin_cases a <;> fin_cases b <;> simp [e01, e02, e12] at hab hne ⊢
          · cases b <;> decide
        right_inv := fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> decide }
    refine ⟨φ, ψ, fun s => ?_⟩
    rcases s with ⟨⟨⟨a, b⟩, hab⟩, hne⟩ | b
    · fin_cases a <;> fin_cases b <;>
        simp [K3, e01, e02, e12, cycle4Match, φ, ψ] at hab hne ⊢
    · cases b <;>
        simp [K3, e02, cycle4Match, φ, ψ, Sym2.eq_swap]
  have hsub : K3.IsSubdivision (FinMultigraph.sum cycle4Match) :=
    FinMultigraph.IsSubdivision.step e02
      (FinMultigraph.IsSubdivision.of_iso ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl⟩) hiso
  exact ⟨Fin 4, Σ _ : Fin 2, Fin 2, FinMultigraph.sum cycle4Match, hsub,
    ⟨Equiv.refl _ |>.toEmbedding, Equiv.refl _ |>.toEmbedding, fun _ => rfl⟩⟩

/-- Lower bound `2 ≤ ω` over any field `F`, from conciseness of `T_{K_3, n}` (mode 0 has
dimension `n^2`). -/
theorem two_le_matMulExp (F : Type*) [Field F] : (2 : ℝ) ≤ matMulExp F := by
  rw [← graphExponent_K3_eq_matMulExp F, graphExponent_eq_sInf]
  refine le_csInf (graphExponent_set_nonempty F (FinMultigraph.completeGraph 3)) fun β hβ => ?_
  rcases hβ with ⟨hβ0, C, hC⟩
  -- For every `n ≥ 1`, `n^2 ≤ tensorRank (graphTensor F K_3 n) ≤ C * n^β`.
  have hconc : ∀ n : ℕ, 1 ≤ n →
      n ^ 2 ≤ tensorRank (graphTensor F (FinMultigraph.completeGraph 3) n) := by
    intro n hn
    have hcard : Fintype.card ((FinMultigraph.completeGraph 3).Incident 0 → Fin n) = n ^ 2 := by
      have hdeg : Fintype.card ((FinMultigraph.completeGraph 3).Incident 0) = 2 := by decide
      rw [Fintype.card_fun, Fintype.card_fin, hdeg]
    rw [← hcard]
    exact card_le_tensorRank_of_isConcise
      (graphTensor_isConcise (F := F) (FinMultigraph.completeGraph 3) hn) 0
  by_contra hlt
  push Not at hlt
  have hδ : 0 < 2 - β := by linarith
  have htend : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (2 - β)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn1, hbig⟩ :=
    ((Filter.eventually_ge_atTop 1).and (htend.eventually_gt_atTop C)).exists
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have h1 : ((n : ℝ) ^ 2) ≤ C * (n : ℝ) ^ β := by
    calc (n : ℝ) ^ 2 = ((n ^ 2 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (tensorRank (graphTensor F (FinMultigraph.completeGraph 3) n) : ℝ) := by
          exact_mod_cast hconc n hn1
      _ ≤ C * (n : ℝ) ^ β := hC n hn1
  have h2 : (n : ℝ) ^ (2 - β) * (n : ℝ) ^ β = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_add hnpos, sub_add_cancel, Real.rpow_two]
  have h3 : C * (n : ℝ) ^ β < (n : ℝ) ^ (2 - β) * (n : ℝ) ^ β :=
    mul_lt_mul_of_pos_right hbig (Real.rpow_pos_of_pos hnpos β)
  linarith

/-- Theorem 4.1 (`main.tex:858-864`): over any field `F`, submultiplicativity of arithmetic circuit
complexity on 4-mode tensors implies `ω = 2`. -/
theorem thm_submult_4mode_omega_two (F : Type*) [Field F] (hSub : IsSubmultOn F 4) :
    matMulExp F = 2 := by
  apply le_antisymm _ (two_le_matMulExp F)
  rw [← graphExponent_K3_eq_matMulExp F, graphExponent_eq_sInf]
  refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨by norm_num, 384, fun n hn => ?_⟩
  have hSub' : IsSubmultOn F (Fintype.card (Fin 4)) := by rwa [Fintype.card_fin]
  have hC4 : circuitComplexity (graphTensor F (FinMultigraph.sum cycle4Match) n) ≤
      2 ^ 2 * (Fintype.card (Fin 4)) ^ 2 * n ^ (2 * 1) :=
    lem_submult_general F cycle4Match (by decide : 1 ≤ 2) cycle4Match_isMultiMatching hn hSub'
  have hproj : IsProjection (graphTensor F (FinMultigraph.completeGraph 3) n)
      (graphTensor F (FinMultigraph.sum cycle4Match) n) :=
    lem_graph_tensor_topological_subgraph F completeGraph3_isTopSubgraph_cycle4 hn
  have hCK3 : circuitComplexity (graphTensor F (FinMultigraph.completeGraph 3) n) ≤ 64 * n ^ 2 := by
    have h1 := (circuitComplexity_le_of_isProjection hproj).trans hC4
    simpa using h1
  have hRK3 : tensorRank (graphTensor F (FinMultigraph.completeGraph 3) n) ≤ 384 * n ^ 2 := by
    have h1 := tensorRank_le_six_mul_circuitComplexity
      (graphTensor F (FinMultigraph.completeGraph 3) n)
    omega
  rw [Real.rpow_two]
  exact_mod_cast hRK3

end Papers.arxiv_2602_11975
