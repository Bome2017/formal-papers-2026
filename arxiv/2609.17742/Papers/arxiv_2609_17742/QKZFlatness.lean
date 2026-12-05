module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Tarasov, Alexander Varchenko,
   "Monodromy Eigenvectors for Difference Equations with Root-of-Unity Step", arXiv:2609.17742
   (v2), https://arxiv.org/abs/2609.17742v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17742.MultConnection

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import all Papers.arxiv_2609_17742.MultConnection
import Papers.arxiv_2609_17742.YangBaxter

/-!
# Flatness and Resonant Monodromy of the Trigonometric qKZ Connection

This module formalizes Sections 4.3 and 4.4 of Tarasov–Varchenko:
1. Flatness of the trigonometric qKZ operators `K_m(z)` on `WeightSpace q μ r`
   (`qkzOp_flat`, eq. `\eqref{f qKZ}`), proved via the Cherednik / Frenkel–Reshetikhin argument
   combining the `n`-site Yang–Baxter equation (`rMatrixOnWeight_ybe`), disjoint commutativity,
   unitarity (`rMatrixOnWeight_unitarity`), and twist commutation relations, together with the
   `GL`-valued flat connection statement `isMulFlatConnOn_qkz` and non-vacuity `qkzDomain_nonempty`.
2. Resonant monodromy operators `\tilde K_l(z)` at roots of unity (`qkzMonodromyOp`,
   `qkzMonodromyGL`), their intertwining and pairwise commutativity relations
   (`qkzMonodromy_shift_mul`, `qkzMonodromy_comm`, eqs. `\eqref{Klm=ml}`, `\eqref{KLL=LL}`),
   preservation of flat sections (`isMulFlatSectionOn_qkzMonodromy`), and the lattice lifting
   isomorphism `\Gamma(\mathcal{O}_{z^0}) ≃ₗ[ℂ] WeightSpace q μ r` (`qkzFlatSectionEquiv`) with
   commuting monodromy action (`qkzFlatSectionMonodromy_comm`).

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2609_17742

public section

/-! ### Part 1: Flatness of the Trigonometric qKZ Connection (Sec. 4.3) -/

section QKZFlatnessProof
variable {q : ℂ} {n : ℕ} {μ : Fin n → ℂ}

/-- Ordered product `R^{(a, lo+d-1)}(c z_a / z_{lo+d-1}) ⋯ R^{(a, lo)}(c z_a / z_{lo})`,
skipping indices outside `< n` or equal to `a`. -/
private noncomputable def rProd (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ) (a : Fin n) (c : ℂ)
    (z : Fin n → ℂ) (lo : ℕ) : ℕ → Module.End ℂ (WeightSpace q μ r)
  | 0 => 1
  | d + 1 =>
    if h : lo + d < n ∧ lo + d ≠ a.1 then
      let j : Fin n := ⟨lo + d, h.1⟩
      rMatrixOnWeight hq hμ r a j
        (fun heq ↦ h.2 (congrArg Fin.val heq).symm) (c * z a / z j) *
        rProd hq hμ r a c z lo d
    else rProd hq hμ r a c z lo d

private theorem rProd_succ_of_valid (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ) (a : Fin n) (c : ℂ)
    (z : Fin n → ℂ) {lo d : ℕ} (h1 : lo + d < n) (h2 : lo + d ≠ a.1) :
    rProd hq hμ r a c z lo (d + 1) =
      rMatrixOnWeight hq hμ r a ⟨lo + d, h1⟩
        (fun heq ↦ h2 (congrArg Fin.val heq).symm) (c * z a / z ⟨lo + d, h1⟩) *
        rProd hq hμ r a c z lo d := by
  simp [rProd, h1, h2]

private theorem rProd_one_of_valid (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ) (a : Fin n) (c : ℂ)
    (z : Fin n → ℂ) {j : Fin n} (haj : a ≠ j) :
    rProd hq hμ r a c z j.1 1 = rMatrixOnWeight hq hμ r a j haj (c * z a / z j) := by
  have h1 : j.1 + 0 < n := by omega
  have h2 : j.1 + 0 ≠ a.1 := fun h ↦ haj (Fin.ext (by omega)).symm
  rw [rProd_succ_of_valid hq hμ r a c z h1 h2, rProd, mul_one]
  simp

private theorem rProd_add (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ) (a : Fin n) (c : ℂ)
    (z : Fin n → ℂ) (lo d₁ d₂ : ℕ) :
    rProd hq hμ r a c z lo (d₁ + d₂) =
      rProd hq hμ r a c z (lo + d₁) d₂ * rProd hq hμ r a c z lo d₁ := by
  induction d₂ with
  | zero => simp [rProd]
  | succ d₂ ih =>
    rw [← Nat.add_assoc]
    simp only [rProd, Nat.add_assoc, ih]
    split_ifs <;> simp only [mul_assoc]

private theorem rProd_congr_z (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ) (a : Fin n) (c : ℂ)
    {z₁ z₂ : Fin n → ℂ} {lo d : ℕ} (ha : z₁ a = z₂ a)
    (hz : ∀ j : Fin n, lo ≤ j.1 → j.1 < lo + d → j ≠ a → z₁ j = z₂ j) :
    rProd hq hμ r a c z₁ lo d = rProd hq hμ r a c z₂ lo d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [rProd]
    have hih := ih fun j hlo hlt hja ↦ hz j hlo (by omega) hja
    split_ifs with h
    · have hj : z₁ ⟨lo + d, h.1⟩ = z₂ ⟨lo + d, h.1⟩ :=
        hz ⟨lo + d, h.1⟩ (by dsimp only; omega) (by dsimp only; omega)
          (fun heq ↦ h.2 (congrArg Fin.val heq))
      rw [ha, hj, hih]
    · exact hih

private theorem qkzLeftProdUpto_eq_rProd (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (p : ℂ) (r : ℕ)
    (m : Fin n) (z : Fin n → ℂ) {s : ℕ} (hs : s ≤ m.1) :
    qkzLeftProdUpto hq hμ p r m z s = rProd hq hμ r m p z 0 s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hslt : s < m.1 := Nat.lt_of_succ_le hs
    rw [qkzLeftProdUpto_succ_of_lt hq hμ p r m z hslt,
      rProd_succ_of_valid hq hμ r m p z (by omega) (by omega), ih (le_of_lt hslt)]
    simp only [Nat.zero_add]

private theorem qkzLeftProd_eq_rProd (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (p : ℂ) (r : ℕ)
    (m : Fin n) (z : Fin n → ℂ) :
    qkzLeftProd hq hμ p r m z = rProd hq hμ r m p z 0 m.1 :=
  qkzLeftProdUpto_eq_rProd hq hμ p r m z le_rfl

private theorem qkzRightProdUpto_eq_rProd (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ)
    (m : Fin n) (z : Fin n → ℂ) {d : ℕ} (hd : m.1 + 1 + d ≤ n) :
    qkzRightProdUpto hq hμ r m z d = rProd hq hμ r m 1 z (m.1 + 1) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hdlt : m.1 + 1 + d < n := by omega
    rw [qkzRightProdUpto_succ_of_lt hq hμ r m z hdlt,
      rProd_succ_of_valid hq hμ r m 1 z hdlt (by omega), ih (by omega), one_mul]

private theorem qkzRightProd_eq_rProd (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ)
    (m : Fin n) (z : Fin n → ℂ) :
    qkzRightProd hq hμ r m z = rProd hq hμ r m 1 z (m.1 + 1) (n - (m.1 + 1)) :=
  qkzRightProdUpto_eq_rProd hq hμ r m z (by omega)

private theorem rMatrixOnWeight_comm_rProd (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ)
    {u v a : Fin n} (huv : u ≠ v) (hua : u ≠ a) (hva : v ≠ a) (x c : ℂ) (z : Fin n → ℂ)
    {lo d : ℕ} (hu : u.1 < lo ∨ lo + d ≤ u.1) (hv : v.1 < lo ∨ lo + d ≤ v.1) :
    rMatrixOnWeight hq hμ r u v huv x * rProd hq hμ r a c z lo d =
      rProd hq hμ r a c z lo d * rMatrixOnWeight hq hμ r u v huv x := by
  induction d with
  | zero => simp [rProd]
  | succ d ih =>
    have hu' : u.1 < lo ∨ lo + d ≤ u.1 := hu.imp id (by omega)
    have hv' : v.1 < lo ∨ lo + d ≤ v.1 := hv.imp id (by omega)
    simp only [rProd]
    split_ifs with h
    · let j : Fin n := ⟨lo + d, h.1⟩
      have huj : u ≠ j := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp [j] at this; omega
      have hvj : v ≠ j := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp [j] at this; omega
      have hcomm : rMatrixOnWeight hq hμ r u v huv x *
            rMatrixOnWeight hq hμ r a j
              (fun heq ↦ h.2 (congrArg Fin.val heq).symm) (c * z a / z j) =
          rMatrixOnWeight hq hμ r a j
              (fun heq ↦ h.2 (congrArg Fin.val heq).symm) (c * z a / z j) *
            rMatrixOnWeight hq hμ r u v huv x :=
        rMatrixOnWeight_comm_of_disjoint hq hμ r huv _ hua huj hva hvj x (c * z a / z j)
      rw [← mul_assoc, hcomm, mul_assoc, ih hu' hv', mul_assoc]
    · exact ih hu' hv'

private theorem rProd_comm_rProd (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ)
    {a b : Fin n} (hab : a ≠ b) (c₁ c₂ : ℂ) (z₁ z₂ : Fin n → ℂ) {lo₁ d₁ lo₂ d₂ : ℕ}
    (ha : a.1 < lo₂ ∨ lo₂ + d₂ ≤ a.1) (hb : b.1 < lo₁ ∨ lo₁ + d₁ ≤ b.1)
    (hdisj : ∀ k, lo₁ ≤ k → k < lo₁ + d₁ → k < lo₂ ∨ lo₂ + d₂ ≤ k) :
    rProd hq hμ r a c₁ z₁ lo₁ d₁ * rProd hq hμ r b c₂ z₂ lo₂ d₂ =
      rProd hq hμ r b c₂ z₂ lo₂ d₂ * rProd hq hμ r a c₁ z₁ lo₁ d₁ := by
  induction d₁ with
  | zero => simp [rProd]
  | succ d₁ ih =>
    have hb' : b.1 < lo₁ ∨ lo₁ + d₁ ≤ b.1 := hb.imp id (by omega)
    have hdisj' : ∀ k, lo₁ ≤ k → k < lo₁ + d₁ → k < lo₂ ∨ lo₂ + d₂ ≤ k :=
      fun k h1 h2 ↦ hdisj k h1 (by omega)
    simp only [rProd]
    split_ifs with h
    · let j : Fin n := ⟨lo₁ + d₁, h.1⟩
      have hjb : j ≠ b := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp [j] at this; omega
      have hj2 : j.1 < lo₂ ∨ lo₂ + d₂ ≤ j.1 := hdisj (lo₁ + d₁) (by omega) (by omega)
      have hcomm := rMatrixOnWeight_comm_rProd hq hμ r
        (fun heq ↦ h.2 (congrArg Fin.val heq).symm) hab hjb (c₁ * z₁ a / z₁ j) c₂ z₂ ha hj2
      rw [mul_assoc, ih hb' hdisj', ← mul_assoc, hcomm, mul_assoc]
    · exact ih hb' hdisj'

private theorem twistOp_comm_rProd (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ : ℂ) (r : ℕ)
    {u a : Fin n} (hua : u ≠ a) (c : ℂ) (z : Fin n → ℂ) {lo d : ℕ}
    (hu : u.1 < lo ∨ lo + d ≤ u.1) :
    twistOp hq hμ κ r u * rProd hq hμ r a c z lo d =
      rProd hq hμ r a c z lo d * twistOp hq hμ κ r u := by
  induction d with
  | zero => simp [rProd]
  | succ d ih =>
    have hu' : u.1 < lo ∨ lo + d ≤ u.1 := hu.imp id (by omega)
    simp only [rProd]
    split_ifs with h
    · let j : Fin n := ⟨lo + d, h.1⟩
      have huj : u ≠ j := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp [j] at this; omega
      rw [← mul_assoc,
        twistOp_comm_rMatrixOnWeight_of_ne hq hμ κ r _ hua huj (c * z a / z j),
        mul_assoc, ih hu', mul_assoc]
    · exact ih hu'

/-- Yang–Baxter pushing identity: `R^{(a, b)}(c_a z_a / (c_b z_b))` intertwines the ordered
products `rProd a c_a z lo d * rProd b c_b z lo d` into `rProd b c_b z lo d * rProd a c_a z lo d`.
-/
private theorem rMatrix_mul_rProd_mul_rProd (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ)
    {a b : Fin n} (hab : a ≠ b) {ca cb : ℂ} (hcb : cb ≠ 0) {z : Fin n → ℂ} (hzb : z b ≠ 0)
    {lo d : ℕ} (ha : a.1 < lo ∨ lo + d ≤ a.1) (hb : b.1 < lo ∨ lo + d ≤ b.1)
    (hdab : rMatrixDenom q (μ a) (μ b) (ca * z a / (cb * z b)) r ≠ 0)
    (hda : ∀ j : Fin n, lo ≤ j.1 → j.1 < lo + d →
      rMatrixDenom q (μ a) (μ j) (ca * z a / z j) r ≠ 0)
    (hdb : ∀ j : Fin n, lo ≤ j.1 → j.1 < lo + d →
      rMatrixDenom q (μ b) (μ j) (cb * z b / z j) r ≠ 0) :
    rMatrixOnWeight hq hμ r a b hab (ca * z a / (cb * z b)) *
        rProd hq hμ r a ca z lo d * rProd hq hμ r b cb z lo d =
      rProd hq hμ r b cb z lo d * rProd hq hμ r a ca z lo d *
        rMatrixOnWeight hq hμ r a b hab (ca * z a / (cb * z b)) := by
  induction d with
  | zero => simp [rProd]
  | succ d ih =>
    have ha' : a.1 < lo ∨ lo + d ≤ a.1 := ha.imp id (by omega)
    have hb' : b.1 < lo ∨ lo + d ≤ b.1 := hb.imp id (by omega)
    have hda' : ∀ j : Fin n, lo ≤ j.1 → j.1 < lo + d →
        rMatrixDenom q (μ a) (μ j) (ca * z a / z j) r ≠ 0 :=
      fun j h1 h2 ↦ hda j h1 (by omega)
    have hdb' : ∀ j : Fin n, lo ≤ j.1 → j.1 < lo + d →
        rMatrixDenom q (μ b) (μ j) (cb * z b / z j) r ≠ 0 :=
      fun j h1 h2 ↦ hdb j h1 (by omega)
    have hih := ih ha' hb' hda' hdb'
    by_cases hlt : lo + d < n
    · have hna : lo + d ≠ a.1 := by omega
      have hnb : lo + d ≠ b.1 := by omega
      let j : Fin n := ⟨lo + d, hlt⟩
      have haj : a ≠ j := fun heq ↦ hna (congrArg Fin.val heq).symm
      have hbj : b ≠ j := fun heq ↦ hnb (congrArg Fin.val heq).symm
      rw [rProd_succ_of_valid hq hμ r a ca z hlt hna,
        rProd_succ_of_valid hq hμ r b cb z hlt hnb]
      set x := ca * z a / (cb * z b)
      set y := cb * z b / z j
      have hxy : x * y = ca * z a / z j := by
        dsimp only [x, y]; field_simp [hcb, hzb]
      set Rab := rMatrixOnWeight hq hμ r a b hab x
      set Raj := rMatrixOnWeight hq hμ r a j haj (ca * z a / z j)
      set Rbj := rMatrixOnWeight hq hμ r b j hbj y
      set LA := rProd hq hμ r a ca z lo d
      set LB := rProd hq hμ r b cb z lo d
      have hLA_B : LA * Rbj = Rbj * LA :=
        (rMatrixOnWeight_comm_rProd hq hμ r hbj hab.symm haj.symm y ca z hb' (Or.inr le_rfl)).symm
      have hA_LB : Raj * LB = LB * Raj :=
        rMatrixOnWeight_comm_rProd hq hμ r haj hab hbj.symm (ca * z a / z j) cb z ha'
          (Or.inr le_rfl)
      have hybe : Rab * Raj * Rbj = Rbj * Raj * Rab := by
        rw [show Raj = rMatrixOnWeight hq hμ r a j haj (x * y) by rw [hxy]]
        exact rMatrixOnWeight_ybe hq hμ r hab haj hbj x y hdab
          (by rw [hxy]; exact hda j (by dsimp [j]; omega) (by dsimp [j]; omega))
          (hdb j (by dsimp [j]; omega) (by dsimp [j]; omega))
      calc Rab * (Raj * LA) * (Rbj * LB)
          = Rab * Raj * (LA * Rbj) * LB := by simp only [mul_assoc]
        _ = (Rab * Raj * Rbj) * LA * LB := by rw [hLA_B]; simp only [mul_assoc]
        _ = Rbj * Raj * (Rab * LA * LB) := by rw [hybe]; simp only [mul_assoc]
        _ = Rbj * (Raj * LB) * LA * Rab := by rw [hih]; simp only [mul_assoc]
        _ = (Rbj * LB) * (Raj * LA) * Rab := by rw [hA_LB]; simp only [mul_assoc]
    · have h1 : ¬ (lo + d < n ∧ lo + d ≠ a.1) := fun h ↦ hlt h.1
      have h2 : ¬ (lo + d < n ∧ lo + d ≠ b.1) := fun h ↦ hlt h.1
      simp only [rProd, h1, h2, dite_false]
      exact hih

private theorem qkzOp_flat_of_lt (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ : ℂ) {p : ℂ} (hp : p ≠ 0)
    (r : ℕ) {z : Fin n → ℂ} (hz : z ∈ qkzDomain q μ p r) {l m : Fin n} (hlm : l < m) :
    qkzOp hq hμ κ p r m (mulShift z l p) * qkzOp hq hμ κ p r l z =
      qkzOp hq hμ κ p r l (mulShift z m p) * qkzOp hq hμ κ p r m z := by
  have hne : l ≠ m := ne_of_lt hlm
  have hlt_val : l.1 < m.1 := hlm
  let d₁ : ℕ := l.1
  let d₂ : ℕ := m.1 - (l.1 + 1)
  let d₃ : ℕ := n - (m.1 + 1)
  have hm_eq : (d₁ + 1) + d₂ = m.1 := by dsimp only [d₁, d₂]; omega
  have hr_eq : (d₂ + 1) + d₃ = n - (l.1 + 1) := by dsimp only [d₂, d₃]; omega
  have hl1_eq : 0 + (d₁ + 1) = l.1 + 1 := by dsimp only [d₁]; omega
  have hm1_eq : l.1 + 1 + (d₂ + 1) = m.1 + 1 := by dsimp only [d₂]; omega
  have hld2_eq : l.1 + 1 + d₂ = m.1 := by dsimp only [d₂]; omega
  set L₁l := rProd hq hμ r l p z 0 d₁
  set L₂l := rProd hq hμ r l 1 z (l.1 + 1) d₂
  set L₃l := rProd hq hμ r l 1 z (m.1 + 1) d₃
  set L₁m := rProd hq hμ r m p z 0 d₁
  set L₂m := rProd hq hμ r m p z (l.1 + 1) d₂
  set L₃m := rProd hq hμ r m 1 z (m.1 + 1) d₃
  set Tl := twistOp hq hμ κ r l
  set Tm := twistOp hq hμ κ r m
  set Rlm_0 := rMatrixOnWeight hq hμ r l m hne (z l / z m)
  set Rml_0 := rMatrixOnWeight hq hμ r m l hne.symm (z m / z l)
  set Rlm_p := rMatrixOnWeight hq hμ r l m hne (z l / (p * z m))
  set Rml_p := rMatrixOnWeight hq hμ r m l hne.symm (p * z m / z l)
  -- Factorizations of the four qKZ operators into interval products
  have hKl : qkzOp hq hμ κ p r l z = L₁l * Tl * L₃l * Rlm_0 * L₂l := by
    rw [qkzOp_def, qkzLeftProd_eq_rProd, qkzRightProd_eq_rProd]
    rw [show rProd hq hμ r l 1 z (l.1 + 1) (n - (l.1 + 1)) = L₃l * (Rlm_0 * L₂l) by
      rw [← hr_eq, rProd_add, rProd_add, hm1_eq, hld2_eq,
        rProd_one_of_valid hq hμ r l 1 z hne, one_mul]]
    simp only [mul_assoc, L₁l, Tl, d₁]
  have hKm : qkzOp hq hμ κ p r m z = L₂m * Rml_p * L₁m * Tm * L₃m := by
    rw [qkzOp_def, qkzLeftProd_eq_rProd, qkzRightProd_eq_rProd]
    rw [show rProd hq hμ r m p z 0 m.1 = L₂m * (Rml_p * L₁m) by
      rw [← hm_eq, rProd_add, rProd_add, hl1_eq, Nat.zero_add,
        rProd_one_of_valid hq hμ r m p z hne.symm]]
    simp only [mul_assoc, L₃m, Tm, d₃]
  have hKm_shift : qkzOp hq hμ κ p r m (mulShift z l p) = L₂m * Rml_0 * L₁m * Tm * L₃m := by
    rw [qkzOp_def, qkzLeftProd_eq_rProd, qkzRightProd_eq_rProd]
    have hL2 : rProd hq hμ r m p (mulShift z l p) (l.1 + 1) d₂ = L₂m :=
      rProd_congr_z hq hμ r m p (mulShift_ne z hne.symm p) fun j hlo _ _ ↦
        mulShift_ne z (fun heq ↦ by subst heq; omega) p
    have hL1 : rProd hq hμ r m p (mulShift z l p) 0 d₁ = L₁m :=
      rProd_congr_z hq hμ r m p (mulShift_ne z hne.symm p) fun j _ hhi _ ↦
        mulShift_ne z (fun heq ↦ by subst heq; dsimp only [d₁] at hhi; omega) p
    have hL3 : rProd hq hμ r m 1 (mulShift z l p) (m.1 + 1) d₃ = L₃m :=
      rProd_congr_z hq hμ r m 1 (mulShift_ne z hne.symm p) fun j hlo _ _ ↦
        mulShift_ne z (fun heq ↦ by subst heq; omega) p
    have harg : p * mulShift z l p m / mulShift z l p l = z m / z l := by
      rw [mulShift_ne z hne.symm p, mulShift_same, mul_div_mul_left _ _ hp]
    rw [show rProd hq hμ r m p (mulShift z l p) 0 m.1 = L₂m * (Rml_0 * L₁m) by
      rw [← hm_eq, rProd_add, rProd_add, hl1_eq, Nat.zero_add,
        rProd_one_of_valid hq hμ r m p (mulShift z l p) hne.symm, hL2, hL1, harg]]
    rw [show rProd hq hμ r m 1 (mulShift z l p) (m.1 + 1) (n - (m.1 + 1)) = L₃m from hL3]
    simp only [mul_assoc, Tm]
  have hKl_shift : qkzOp hq hμ κ p r l (mulShift z m p) = L₁l * Tl * L₃l * Rlm_p * L₂l := by
    rw [qkzOp_def, qkzLeftProd_eq_rProd, qkzRightProd_eq_rProd]
    have hL1 : rProd hq hμ r l p (mulShift z m p) 0 d₁ = L₁l :=
      rProd_congr_z hq hμ r l p (mulShift_ne z hne p) fun j _ hhi _ ↦
        mulShift_ne z (fun heq ↦ by subst heq; dsimp only [d₁] at hhi; omega) p
    have hL2 : rProd hq hμ r l 1 (mulShift z m p) (l.1 + 1) d₂ = L₂l :=
      rProd_congr_z hq hμ r l 1 (mulShift_ne z hne p) fun j _ hhi _ ↦
        mulShift_ne z (fun heq ↦ by subst heq; dsimp only [d₂] at hhi; omega) p
    have hL3 : rProd hq hμ r l 1 (mulShift z m p) (m.1 + 1) d₃ = L₃l :=
      rProd_congr_z hq hμ r l 1 (mulShift_ne z hne p) fun j hlo _ _ ↦
        mulShift_ne z (fun heq ↦ by subst heq; omega) p
    have harg : 1 * mulShift z m p l / mulShift z m p m = z l / (p * z m) := by
      rw [one_mul, mulShift_ne z hne p, mulShift_same]
    rw [show rProd hq hμ r l p (mulShift z m p) 0 l.1 = L₁l from hL1]
    rw [show rProd hq hμ r l 1 (mulShift z m p) (l.1 + 1) (n - (l.1 + 1)) = L₃l * (Rlm_p * L₂l) by
      rw [← hr_eq, rProd_add, rProd_add, hm1_eq, hld2_eq,
        rProd_one_of_valid hq hμ r l 1 (mulShift z m p) hne, hL3, hL2, harg]]
    simp only [mul_assoc, Tl]
  -- Denominator nonvanishing from `z ∈ qkzDomain q μ p r`
  have hd_lm0 : rMatrixDenom q (μ l) (μ m) (z l / z m) r ≠ 0 := by simpa using hz.2 l m hne 0
  have hd_ml0 : rMatrixDenom q (μ m) (μ l) (z m / z l) r ≠ 0 := by simpa using hz.2 m l hne.symm 0
  have hd_lmp : rMatrixDenom q (μ l) (μ m) (z l / (p * z m)) r ≠ 0 := by
    have h := hz.2 l m hne (-1)
    rw [zpow_neg_one] at h; convert h using 2; field_simp [hp, hz.1 m]
  have hd_mlp : rMatrixDenom q (μ m) (μ l) (p * z m / z l) r ≠ 0 := by
    simpa using hz.2 m l hne.symm 1
  -- Three Yang–Baxter pushes (on intervals I₁, I₂, I₃)
  have hybe1 : Rml_0 * L₁m * L₁l = L₁l * L₁m * Rml_0 := by
    have h := rMatrix_mul_rProd_mul_rProd hq hμ r hne.symm hp (hz.1 l) (ca := p) (lo := 0)
      (d := d₁) (Or.inr (by omega)) (Or.inr (by omega))
      (by rwa [mul_div_mul_left _ _ hp])
      (fun j _ hhi ↦ by
        have hmj : m ≠ j := fun heq ↦ by subst heq; omega
        simpa using hz.2 m j hmj 1)
      (fun j _ hhi ↦ by
        have hlj : l ≠ j := fun heq ↦ by subst heq; omega
        simpa using hz.2 l j hlj 1)
    rwa [mul_div_mul_left _ _ hp] at h
  have hybe2 : Rlm_p * L₂l * L₂m = L₂m * L₂l * Rlm_p := by
    have h := rMatrix_mul_rProd_mul_rProd hq hμ r hne hp (hz.1 m) (ca := 1) (lo := l.1 + 1)
      (d := d₂) (Or.inl (by omega)) (Or.inr (by omega))
      (by simpa [one_mul] using hd_lmp)
      (fun j hlo _ ↦ by
        have hlj : l ≠ j := fun heq ↦ by subst heq; omega
        simpa using hz.2 l j hlj 0)
      (fun j _ hhi ↦ by
        have hmj : m ≠ j := fun heq ↦ by subst heq; omega
        simpa using hz.2 m j hmj 1)
    simpa [one_mul] using h
  have hybe3 : L₃m * L₃l * Rlm_0 = Rlm_0 * L₃l * L₃m := by
    have h := rMatrix_mul_rProd_mul_rProd hq hμ r hne one_ne_zero (hz.1 m) (ca := 1)
      (lo := m.1 + 1) (d := d₃) (Or.inl (by omega)) (Or.inl (by omega))
      (by simpa [one_mul] using hd_lm0)
      (fun j hlo _ ↦ by
        have hlj : l ≠ j := fun heq ↦ by subst heq; omega
        simpa using hz.2 l j hlj 0)
      (fun j hlo _ ↦ by
        have hmj : m ≠ j := fun heq ↦ by subst heq; omega
        simpa using hz.2 m j hmj 0)
    simpa [one_mul] using h.symm
  -- Two unitarity cancellations
  have hunit0 : Rml_0 * Rlm_0 = 1 := by
    have h := rMatrixOnWeight_unitarity hq hμ r hne.symm (div_ne_zero (hz.1 m) (hz.1 l)) hd_ml0
      (by rwa [inv_div])
    rwa [inv_div] at h
  have hunitp : Rlm_p * Rml_p = 1 := by
    have hinv : (z l / (p * z m))⁻¹ = p * z m / z l := inv_div (z l) (p * z m)
    have h := rMatrixOnWeight_unitarity hq hμ r hne
      (div_ne_zero (hz.1 l) (mul_ne_zero hp (hz.1 m))) hd_lmp (by rwa [hinv])
    rwa [hinv] at h
  -- Pairwise disjoint commutations between interval products and twists
  have hL3m_L1l : L₃m * L₁l = L₁l * L₃m :=
    rProd_comm_rProd hq hμ r hne.symm 1 p z z (Or.inr (by omega)) (Or.inl (by omega))
      (fun k h1 _ ↦ Or.inr (by omega))
  have hL2m_L1l : L₂m * L₁l = L₁l * L₂m :=
    rProd_comm_rProd hq hμ r hne.symm p p z z (Or.inr (by omega)) (Or.inl (by omega))
      (fun k h1 _ ↦ Or.inr (by omega))
  have hL1m_L3l : L₁m * L₃l = L₃l * L₁m :=
    rProd_comm_rProd hq hμ r hne.symm p 1 z z (Or.inl (by omega)) (Or.inr (by omega))
      (fun k _ h2 ↦ Or.inl (by omega))
  have hL2m_L3l : L₂m * L₃l = L₃l * L₂m :=
    rProd_comm_rProd hq hμ r hne.symm p 1 z z (Or.inl (by omega)) (Or.inl (by omega))
      (fun k _ h2 ↦ Or.inl (by omega))
  have hL3m_L2l : L₃m * L₂l = L₂l * L₃m :=
    rProd_comm_rProd hq hμ r hne.symm 1 1 z z (Or.inr (by omega)) (Or.inl (by omega))
      (fun k h1 _ ↦ Or.inr (by omega))
  have hL1m_L2l : L₁m * L₂l = L₂l * L₁m :=
    rProd_comm_rProd hq hμ r hne.symm p 1 z z (Or.inr (by omega)) (Or.inr (by omega))
      (fun k _ h2 ↦ Or.inl (by omega))
  have hTm_L1l : Tm * L₁l = L₁l * Tm :=
    twistOp_comm_rProd hq hμ κ r hne.symm p z (Or.inr (by omega))
  have hTm_L2l : Tm * L₂l = L₂l * Tm :=
    twistOp_comm_rProd hq hμ κ r hne.symm 1 z (Or.inr (by omega))
  have hTm_L3l : Tm * L₃l = L₃l * Tm :=
    twistOp_comm_rProd hq hμ κ r hne.symm 1 z (Or.inl (by omega))
  have hL1m_Tl : L₁m * Tl = Tl * L₁m :=
    (twistOp_comm_rProd hq hμ κ r hne p z (Or.inr (by omega))).symm
  have hL2m_Tl : L₂m * Tl = Tl * L₂m :=
    (twistOp_comm_rProd hq hμ κ r hne p z (Or.inl (by omega))).symm
  have hL3m_Tl : L₃m * Tl = Tl * L₃m :=
    (twistOp_comm_rProd hq hμ κ r hne 1 z (Or.inl (by omega))).symm
  have hT_comm : Tm * Tl = Tl * Tm := twistOp_comm hq hμ κ κ r m l
  have hpair_twist : Rml_0 * (Tm * Tl) = (Tm * Tl) * Rml_0 :=
    (twistOp_pair_comm_rMatrixOnWeight hq hμ κ r hne.symm (z m / z l)).symm
  -- Reduce both sides to the common normal form `L₁l * Tl * L₃l * L₂m * L₂l * L₁m * Tm * L₃m`
  have hLHS : qkzOp hq hμ κ p r m (mulShift z l p) * qkzOp hq hμ κ p r l z =
      L₁l * Tl * L₃l * L₂m * L₂l * L₁m * Tm * L₃m := by
    rw [hKm_shift, hKl]
    calc L₂m * Rml_0 * L₁m * Tm * L₃m * (L₁l * Tl * L₃l * Rlm_0 * L₂l)
        = L₂m * Rml_0 * L₁m * Tm * (L₃m * L₁l) * Tl * L₃l * Rlm_0 * L₂l := by simp only [mul_assoc]
      _ = L₂m * Rml_0 * L₁m * (Tm * L₁l) * L₃m * Tl * L₃l * Rlm_0 * L₂l := by
          rw [hL3m_L1l]; simp only [mul_assoc]
      _ = L₂m * (Rml_0 * L₁m * L₁l) * Tm * (L₃m * Tl) * L₃l * Rlm_0 * L₂l := by
          rw [hTm_L1l]; simp only [mul_assoc]
      _ = L₂m * L₁l * L₁m * Rml_0 * (Tm * Tl) * (L₃m * L₃l * Rlm_0) * L₂l := by
          rw [hybe1, hL3m_Tl]; simp only [mul_assoc]
      _ = L₂m * L₁l * L₁m * (Rml_0 * (Tm * Tl)) * Rlm_0 * L₃l * L₃m * L₂l := by
          rw [hybe3]; simp only [mul_assoc]
      _ = L₂m * L₁l * L₁m * (Tm * Tl) * (Rml_0 * Rlm_0) * L₃l * L₃m * L₂l := by
          rw [hpair_twist]; simp only [mul_assoc]
      _ = (L₂m * L₁l) * L₁m * (Tm * Tl) * L₃l * L₃m * L₂l := by rw [hunit0, mul_one]
      _ = L₁l * L₂m * (L₁m * Tl) * Tm * L₃l * L₃m * L₂l := by
          rw [hL2m_L1l, hT_comm]; simp only [mul_assoc]
      _ = L₁l * (L₂m * Tl) * L₁m * (Tm * L₃l) * L₃m * L₂l := by
          rw [hL1m_Tl]; simp only [mul_assoc]
      _ = L₁l * Tl * L₂m * (L₁m * L₃l) * Tm * L₃m * L₂l := by
          rw [hL2m_Tl, hTm_L3l]; simp only [mul_assoc]
      _ = L₁l * Tl * (L₂m * L₃l) * L₁m * Tm * (L₃m * L₂l) := by
          rw [hL1m_L3l]; simp only [mul_assoc]
      _ = L₁l * Tl * L₃l * L₂m * L₁m * (Tm * L₂l) * L₃m := by
          rw [hL2m_L3l, hL3m_L2l]; simp only [mul_assoc]
      _ = L₁l * Tl * L₃l * L₂m * (L₁m * L₂l) * Tm * L₃m := by
          rw [hTm_L2l]; simp only [mul_assoc]
      _ = L₁l * Tl * L₃l * L₂m * L₂l * L₁m * Tm * L₃m := by
          rw [hL1m_L2l]; simp only [mul_assoc]
  have hRHS : qkzOp hq hμ κ p r l (mulShift z m p) * qkzOp hq hμ κ p r m z =
      L₁l * Tl * L₃l * L₂m * L₂l * L₁m * Tm * L₃m := by
    rw [hKl_shift, hKm]
    calc L₁l * Tl * L₃l * Rlm_p * L₂l * (L₂m * Rml_p * L₁m * Tm * L₃m)
        = L₁l * Tl * L₃l * (Rlm_p * L₂l * L₂m) * Rml_p * L₁m * Tm * L₃m := by simp only [mul_assoc]
      _ = L₁l * Tl * L₃l * L₂m * L₂l * (Rlm_p * Rml_p) * L₁m * Tm * L₃m := by
          rw [hybe2]; simp only [mul_assoc]
      _ = L₁l * Tl * L₃l * L₂m * L₂l * L₁m * Tm * L₃m := by rw [hunitp, mul_one]
  exact hLHS.trans hRHS.symm

/-- Flatness of the trigonometric qKZ connection on `WeightSpace q μ r` (Sec. 4.3, eq.
`\eqref{f qKZ}`): `K_m(p z_l) K_l(z) = K_l(p z_m) K_m(z)` on `qkzDomain q μ p r`. -/
theorem qkzOp_flat (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ : ℂ) {p : ℂ} (hp : p ≠ 0) (r : ℕ)
    {z : Fin n → ℂ} (hz : z ∈ qkzDomain q μ p r) (l m : Fin n) :
    qkzOp hq hμ κ p r m (mulShift z l p) * qkzOp hq hμ κ p r l z =
      qkzOp hq hμ κ p r l (mulShift z m p) * qkzOp hq hμ κ p r m z := by
  rcases lt_trichotomy l m with hlt | rfl | hgt
  · exact qkzOp_flat_of_lt hq hμ κ hp r hz hlt
  · rfl
  · exact (qkzOp_flat_of_lt hq hμ κ hp r hz hgt).symm

/-- Flatness of the trigonometric qKZ connection at every point of the multiplicative orbit
`\mathcal{O}_{z^0}` of a base point `z0 ∈ qkzDomain q μ p r`. -/
theorem qkzOp_flat_of_mem_mulOrbit (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ : ℂ) {p : ℂ} (hp : p ≠ 0)
    (r : ℕ) {z0 z : Fin n → ℂ} (hz0 : z0 ∈ qkzDomain q μ p r) (hz : z ∈ mulOrbit p z0)
    (l m : Fin n) :
    qkzOp hq hμ κ p r m (mulShift z l p) * qkzOp hq hμ κ p r l z =
      qkzOp hq hμ κ p r l (mulShift z m p) * qkzOp hq hμ κ p r m z :=
  qkzOp_flat hq hμ κ hp r (mulOrbit_subset hp (isMulShiftInvariant_qkzDomain hp r) hz0 hz) l m

/-- The `GL`-valued trigonometric qKZ operators `qkzGL` form a multiplicative discrete flat
connection with step `p` on `qkzDomain q μ p r` (Sec. 4.3, eq. `\eqref{f qKZ}`). -/
theorem isMulFlatConnOn_qkz (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) {κ p : ℂ} (hκ : κ ≠ 0) (hp : p ≠ 0)
    (r : ℕ) : IsMulFlatConnOn p (qkzDomain q μ p r) (qkzGL hq hμ κ p r) := by
  intro z hz l m
  have hinv := isMulShiftInvariant_qkzDomain (q := q) (μ := μ) hp r
  apply Units.ext
  rw [Units.val_mul, Units.val_mul,
    qkzGL_coe_of_mem hq hμ hκ hp r m (hinv z hz l).1,
    qkzGL_coe_of_mem hq hμ hκ hp r l hz,
    qkzGL_coe_of_mem hq hμ hκ hp r l (hinv z hz m).1,
    qkzGL_coe_of_mem hq hμ hκ hp r m hz]
  exact qkzOp_flat hq hμ κ hp r hz l m

/-- Non-vacuity of `qkzDomain q μ p r`: for all nonzero parameters `q, μ, p`, the shift-invariant
non-pole domain `qkzDomain q μ p r` is nonempty. -/
theorem qkzDomain_nonempty (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) {p : ℂ} (hp : p ≠ 0) (r : ℕ) :
    (qkzDomain q μ p r).Nonempty := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨z', hz'⟩ := ih (μ := μ ∘ Fin.castSucc) (fun j ↦ hμ j.castSucc)
    let S : Set ℂ := {(0 : ℂ)} ∪
      (⋃ j : Fin m, ⋃ s : Fin r, ⋃ c : ℤ,
        {μ (Fin.last m) * μ j.castSucc * z' j / ((q ^ 2) ^ s.1 * p ^ c),
         (q ^ 2) ^ s.1 * p ^ c * z' j / (μ j.castSucc * μ (Fin.last m))})
    have hS : S.Countable := (Set.countable_singleton 0).union <|
      Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
        (Set.countable_singleton _).union (Set.countable_singleton _)
    have hpre : (((↑) : ℝ → ℂ) ⁻¹' S).Countable := hS.preimage Complex.ofReal_injective
    have hex : ∃ x : ℝ, (x : ℂ) ∉ S := by
      by_contra hall; push Not at hall
      exact Cardinal.not_countable_real (hpre.mono fun x _ ↦ hall x)
    obtain ⟨x, hx⟩ := hex
    let w : ℂ := (x : ℂ)
    have hw0 : w ≠ 0 := fun h0 ↦ hx (Or.inl h0)
    refine ⟨Fin.snoc z' w, fun i ↦ ?_, fun i j hij c ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simpa [Fin.snoc_last] using hw0
      · simpa [Fin.snoc_castSucc] using hz'.1 i'
    · rw [rMatrixDenom_ne_zero_iff]; intro s hs
      revert hij
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;>
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> intro hij
      · exact absurd rfl hij
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        intro h0
        have hq2s : (q ^ 2) ^ s ≠ 0 := pow_ne_zero s (pow_ne_zero 2 hq)
        have hpc : p ^ c ≠ 0 := zpow_ne_zero c hp
        have hzj : z' j' ≠ 0 := hz'.1 j'
        have hw_eq : w = μ (Fin.last m) * μ j'.castSucc * z' j' / ((q ^ 2) ^ s * p ^ c) := by
          have h1 : (q ^ 2) ^ s * (p ^ c * w / z' j') = μ (Fin.last m) * μ j'.castSucc :=
            (sub_eq_zero.mp h0).symm
          apply (eq_div_iff (mul_ne_zero hq2s hpc)).mpr
          have h2 := congrArg (· * z' j') h1
          rw [mul_assoc, div_mul_cancel₀ _ hzj] at h2
          linear_combination h2
        exact hx (Or.inr (Set.mem_iUnion.mpr ⟨j', Set.mem_iUnion.mpr ⟨⟨s, hs⟩,
          Set.mem_iUnion.mpr ⟨c, Or.inl hw_eq⟩⟩⟩))
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        intro h0
        have hμ_ne : μ i'.castSucc * μ (Fin.last m) ≠ 0 :=
          mul_ne_zero (hμ i'.castSucc) (hμ (Fin.last m))
        have hw_eq : w = (q ^ 2) ^ s * p ^ c * z' i' / (μ i'.castSucc * μ (Fin.last m)) := by
          have h1 : (q ^ 2) ^ s * (p ^ c * z' i' / w) = μ i'.castSucc * μ (Fin.last m) :=
            (sub_eq_zero.mp h0).symm
          apply (eq_div_iff hμ_ne).mpr
          have h2 := congrArg (· * w) h1
          rw [mul_assoc, div_mul_cancel₀ _ hw0] at h2
          linear_combination -h2
        exact hx (Or.inr (Set.mem_iUnion.mpr ⟨i', Set.mem_iUnion.mpr ⟨⟨s, hs⟩,
          Set.mem_iUnion.mpr ⟨c, Or.inr hw_eq⟩⟩⟩))
      · simp only [Fin.snoc_castSucc]
        have hij' : i' ≠ j' := fun heq ↦ hij (congrArg Fin.castSucc heq)
        exact (rMatrixDenom_ne_zero_iff ..).mp (hz'.2 i' j' hij' c) s hs

end QKZFlatnessProof

/-! ### Part 2: Resonant qKZ Monodromy and Flat Sections (Sec. 4.4) -/

section QKZMonodromy
variable {q : ℂ} {n : ℕ} {μ : Fin n → ℂ}

/-- Ordered `k`-step qKZ monodromy operator `\tilde K_m(z) = K_m(p^{k-1} z_m) ⋯ K_m(p z_m) K_m(z)`
in `Module.End ℂ (WeightSpace q μ r)` (Sec. 4.4, eq. `\eqref{K def}`). -/
noncomputable def qkzMonodromyOp (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ p : ℂ) :
    ℕ → (r : ℕ) → Fin n → (Fin n → ℂ) → Module.End ℂ (WeightSpace q μ r)
  | 0, _, _, _ => 1
  | k + 1, r, m, z =>
      qkzOp hq hμ κ p r m (mulShift z m (p ^ k)) * qkzMonodromyOp hq hμ κ p k r m z

@[simp]
theorem qkzMonodromyOp_zero (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ p : ℂ) (r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) : qkzMonodromyOp hq hμ κ p 0 r m z = 1 := by rfl

@[simp]
theorem qkzMonodromyOp_succ (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ p : ℂ) (k r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) :
    qkzMonodromyOp hq hμ κ p (k + 1) r m z =
      qkzOp hq hμ κ p r m (mulShift z m (p ^ k)) * qkzMonodromyOp hq hμ κ p k r m z := by rfl

theorem qkzMonodromyOp_succ_left (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ p : ℂ) (k r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) :
    qkzMonodromyOp hq hμ κ p (k + 1) r m z =
      qkzMonodromyOp hq hμ κ p k r m (mulShift z m p) * qkzOp hq hμ κ p r m z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qkzMonodromyOp_succ, ih, qkzMonodromyOp_succ, ← mul_assoc, mulShift_mulShift_same,
      pow_succ']

/-- `GL`-valued ordered `k`-step qKZ monodromy `\tilde K_m(z)` (Sec. 4.4, eq. `\eqref{K def}`). -/
noncomputable def qkzMonodromyGL (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ p : ℂ) (k r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) : LinearMap.GeneralLinearGroup ℂ (WeightSpace q μ r) :=
  mulMonodromy p k (qkzGL hq hμ κ p r) m z

theorem qkzMonodromyGL_def (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ p : ℂ) (k r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) :
    qkzMonodromyGL hq hμ κ p k r m z = mulMonodromy p k (qkzGL hq hμ κ p r) m z := by rfl

@[simp]
theorem qkzMonodromyGL_zero (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ p : ℂ) (r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) : qkzMonodromyGL hq hμ κ p 0 r m z = 1 := by rfl

@[simp]
theorem qkzMonodromyGL_succ (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ p : ℂ) (k r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) :
    qkzMonodromyGL hq hμ κ p (k + 1) r m z =
      qkzGL hq hμ κ p r m (mulShift z m (p ^ k)) * qkzMonodromyGL hq hμ κ p k r m z := by rfl

/-- On `qkzDomain q μ p r`, the underlying endomorphism of `mulMonodromy p k (qkzGL ...)` agrees
with `qkzMonodromyOp`. -/
theorem qkzMonodromyGL_coe_of_mem (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) {κ p : ℂ} (hκ : κ ≠ 0)
    (hp : p ≠ 0) (k r : ℕ) (m : Fin n) {z : Fin n → ℂ} (hz : z ∈ qkzDomain q μ p r) :
    (qkzMonodromyGL hq hμ κ p k r m z : Module.End ℂ (WeightSpace q μ r)) =
      qkzMonodromyOp hq hμ κ p k r m z := by
  induction k with
  | zero => simp [qkzMonodromyGL]
  | succ k ih =>
    have hinv := isMulShiftInvariant_qkzDomain (q := q) (μ := μ) hp r
    rw [qkzMonodromyGL_succ, Units.val_mul,
      qkzGL_coe_of_mem hq hμ hκ hp r m (hinv.mulShift_pow hz m k), ih, qkzMonodromyOp_succ]

/-- Intertwining relation `\tilde K_l(p z_m) K_m(z) = K_m(z) \tilde K_l(z)` in `GL(WeightSpace)`
(Sec. 4.4, Lemma, eq. `\eqref{Klm=ml}`). -/
theorem qkzMonodromy_shift_mul (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) {κ p : ℂ} (hκ : κ ≠ 0)
    (hp0 : p ≠ 0) {k : ℕ} (hp : p ^ k = 1) (r : ℕ) (l m : Fin n) {z : Fin n → ℂ}
    (hz : z ∈ qkzDomain q μ p r) :
    mulMonodromy p k (qkzGL hq hμ κ p r) l (mulShift z m p) * qkzGL hq hμ κ p r m z =
      qkzGL hq hμ κ p r m z * mulMonodromy p k (qkzGL hq hμ κ p r) l z :=
  mulMonodromy_shift_mul_on (isMulShiftInvariant_qkzDomain hp0 r)
    (isMulFlatConnOn_qkz hq hμ hκ hp0 r) hp l m hz

/-- Intertwining relation `\tilde K_l(p z_m) K_m(z) = K_m(z) \tilde K_l(z)` in
`Module.End ℂ (WeightSpace q μ r)` (Sec. 4.4, Lemma, eq. `\eqref{Klm=ml}`). -/
theorem qkzMonodromyOp_shift_mul (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ : ℂ) {p : ℂ} (hp0 : p ≠ 0)
    {k : ℕ} (hp : p ^ k = 1) (r : ℕ) (l m : Fin n) {z : Fin n → ℂ} (hz : z ∈ qkzDomain q μ p r) :
    qkzMonodromyOp hq hμ κ p k r l (mulShift z m p) * qkzOp hq hμ κ p r m z =
      qkzOp hq hμ κ p r m z * qkzMonodromyOp hq hμ κ p k r l z := by
  have hinv := isMulShiftInvariant_qkzDomain (q := q) (μ := μ) hp0 r
  by_cases hlm : l = m
  · subst hlm
    rw [← qkzMonodromyOp_succ_left, qkzMonodromyOp_succ, hp, mulShift_one]
  · suffices ∀ j : ℕ,
        qkzMonodromyOp hq hμ κ p j r l (mulShift z m p) * qkzOp hq hμ κ p r m z =
          qkzOp hq hμ κ p r m (mulShift z l (p ^ j)) * qkzMonodromyOp hq hμ κ p j r l z by
      simpa [hp] using this k
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      rw [qkzMonodromyOp_succ, mul_assoc, ih, ← mul_assoc, mulShift_comm z (Ne.symm hlm),
        ← qkzOp_flat hq hμ κ hp0 r (hinv.mulShift_pow hz l j) l m, mul_assoc,
        mulShift_mulShift_same, ← pow_succ, qkzMonodromyOp_succ]

/-- Pairwise commutativity `\tilde K_l(z) \tilde K_m(z) = \tilde K_m(z) \tilde K_l(z)` in
`GL(WeightSpace)` (Sec. 4.4, Lemma, eq. `\eqref{KLL=LL}`). -/
theorem qkzMonodromy_comm (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) {κ p : ℂ} (hκ : κ ≠ 0) (hp0 : p ≠ 0)
    {k : ℕ} (hp : p ^ k = 1) (r : ℕ) (l m : Fin n) {z : Fin n → ℂ} (hz : z ∈ qkzDomain q μ p r) :
    mulMonodromy p k (qkzGL hq hμ κ p r) l z * mulMonodromy p k (qkzGL hq hμ κ p r) m z =
      mulMonodromy p k (qkzGL hq hμ κ p r) m z * mulMonodromy p k (qkzGL hq hμ κ p r) l z :=
  mulMonodromy_comm_on (isMulShiftInvariant_qkzDomain hp0 r)
    (isMulFlatConnOn_qkz hq hμ hκ hp0 r) hp l m hz

/-- Pairwise commutativity `\tilde K_l(z) \tilde K_m(z) = \tilde K_m(z) \tilde K_l(z)` in
`Module.End ℂ (WeightSpace q μ r)` (Sec. 4.4, Lemma, eq. `\eqref{KLL=LL}`). -/
theorem qkzMonodromyOp_comm (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ : ℂ) {p : ℂ} (hp0 : p ≠ 0)
    {k : ℕ} (hp : p ^ k = 1) (r : ℕ) (l m : Fin n) {z : Fin n → ℂ} (hz : z ∈ qkzDomain q μ p r) :
    qkzMonodromyOp hq hμ κ p k r l z * qkzMonodromyOp hq hμ κ p k r m z =
      qkzMonodromyOp hq hμ κ p k r m z * qkzMonodromyOp hq hμ κ p k r l z := by
  have hinv := isMulShiftInvariant_qkzDomain (q := q) (μ := μ) hp0 r
  suffices ∀ j : ℕ,
      qkzMonodromyOp hq hμ κ p k r l (mulShift z m (p ^ j)) * qkzMonodromyOp hq hμ κ p j r m z =
        qkzMonodromyOp hq hμ κ p j r m z * qkzMonodromyOp hq hμ κ p k r l z by
    have h := this k; rwa [hp, mulShift_one] at h
  intro j; induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mulShift_mulShift_same, qkzMonodromyOp_succ, ← mul_assoc,
      qkzMonodromyOp_shift_mul hq hμ κ hp0 hp r l m (hinv.mulShift_pow hz m j),
      mul_assoc, ih, ← mul_assoc]

/-- Resonant specialization of `qkzMonodromy_comm` for a primitive `k`-th root of unity `p`
(Sec. 4.4). -/
theorem qkzMonodromy_comm_of_isPrimitiveRoot (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) {κ p : ℂ}
    (hκ : κ ≠ 0) {k : ℕ} (hp : IsPrimitiveRoot p k) (hk : k ≠ 0) (r : ℕ) (l m : Fin n)
    {z : Fin n → ℂ} (hz : z ∈ qkzDomain q μ p r) :
    mulMonodromy p k (qkzGL hq hμ κ p r) l z * mulMonodromy p k (qkzGL hq hμ κ p r) m z =
      mulMonodromy p k (qkzGL hq hμ κ p r) m z * mulMonodromy p k (qkzGL hq hμ κ p r) l z :=
  qkzMonodromy_comm hq hμ hκ (hp.ne_zero hk) hp.pow_eq_one r l m hz

/-- Resonant specialization of `qkzMonodromyOp_comm` for a primitive `k`-th root of unity `p`
(Sec. 4.4). -/
theorem qkzMonodromyOp_comm_of_isPrimitiveRoot (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ : ℂ) {p : ℂ}
    {k : ℕ} (hp : IsPrimitiveRoot p k) (hk : k ≠ 0) (r : ℕ) (l m : Fin n) {z : Fin n → ℂ}
    (hz : z ∈ qkzDomain q μ p r) :
    qkzMonodromyOp hq hμ κ p k r l z * qkzMonodromyOp hq hμ κ p k r m z =
      qkzMonodromyOp hq hμ κ p k r m z * qkzMonodromyOp hq hμ κ p k r l z :=
  qkzMonodromyOp_comm hq hμ κ (hp.ne_zero hk) hp.pow_eq_one r l m hz

/-- Applying the qKZ monodromy operator `\tilde K_l(z)` preserves flat sections of `qkzGL` on
`qkzDomain q μ p r` (Sec. 4.4, Corollary). -/
theorem isMulFlatSectionOn_qkzMonodromy (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) {κ p : ℂ} (hκ : κ ≠ 0)
    (hp0 : p ≠ 0) {k : ℕ} (hp : p ^ k = 1) (r : ℕ) (l : Fin n)
    {I : (Fin n → ℂ) → WeightSpace q μ r}
    (hI : IsMulFlatSectionOn p (qkzDomain q μ p r) (qkzGL hq hμ κ p r) I) :
    IsMulFlatSectionOn p (qkzDomain q μ p r) (qkzGL hq hμ κ p r)
      (fun z ↦ (mulMonodromy p k (qkzGL hq hμ κ p r) l z :
        Module.End ℂ (WeightSpace q μ r)) (I z)) :=
  isMulFlatSectionOn_mulMonodromy (isMulShiftInvariant_qkzDomain hp0 r)
    (isMulFlatConnOn_qkz hq hμ hκ hp0 r) hp l hI

/-- Endomorphism-level flat-section preservation: if `I(p z_m) = K_m(z) I(z)` on `qkzDomain`,
then `\tilde K_l(z) I(z)` also satisfies the trigonometric qKZ equations (Sec. 4.4, Corollary). -/
theorem isQkzFlatSection_qkzMonodromyOp (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ : ℂ) {p : ℂ}
    (hp0 : p ≠ 0) {k : ℕ} (hp : p ^ k = 1) (r : ℕ) (l : Fin n)
    {I : (Fin n → ℂ) → WeightSpace q μ r}
    (hI : ∀ z ∈ qkzDomain q μ p r, ∀ m : Fin n, I (mulShift z m p) = qkzOp hq hμ κ p r m z (I z)) :
    ∀ z ∈ qkzDomain q μ p r, ∀ m : Fin n,
      qkzMonodromyOp hq hμ κ p k r l (mulShift z m p) (I (mulShift z m p)) =
        qkzOp hq hμ κ p r m z (qkzMonodromyOp hq hμ κ p k r l z (I z)) := by
  intro z hz m
  rw [hI z hz m]
  simpa [mul_apply_eq_comp] using congrArg
    (fun T : Module.End ℂ (WeightSpace q μ r) ↦ T (I z))
    (qkzMonodromyOp_shift_mul hq hμ κ hp0 hp r l m hz)

/-- Evaluation isomorphism `\Gamma(\mathcal{O}_{z^0}) ≃ₗ[ℂ] WeightSpace q μ r`, `I ↦ I(0)`, for
the lifted qKZ connection on `ℤ^n` (Sec. 4.4). -/
noncomputable def qkzFlatSectionEquiv (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) {κ p : ℂ} (hκ : κ ≠ 0)
    (hp : p ≠ 0) (r : ℕ) {z0 : Fin n → ℂ} (hz0 : z0 ∈ qkzDomain q μ p r) :
    flatSectionOnLattice p (qkzGL hq hμ κ p r) z0 ≃ₗ[ℂ] WeightSpace q μ r :=
  flatSectionOnLatticeEquiv hp (isMulShiftInvariant_qkzDomain hp r)
    (isMulFlatConnOn_qkz hq hμ hκ hp r) hz0

theorem qkzFlatSectionEquiv_def (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) {κ p : ℂ} (hκ : κ ≠ 0)
    (hp : p ≠ 0) (r : ℕ) {z0 : Fin n → ℂ} (hz0 : z0 ∈ qkzDomain q μ p r) :
    qkzFlatSectionEquiv hq hμ hκ hp r hz0 =
      flatSectionOnLatticeEquiv hp (isMulShiftInvariant_qkzDomain hp r)
        (isMulFlatConnOn_qkz hq hμ hκ hp r) hz0 := by rfl

@[simp]
theorem qkzFlatSectionEquiv_apply (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) {κ p : ℂ} (hκ : κ ≠ 0)
    (hp : p ≠ 0) (r : ℕ) {z0 : Fin n → ℂ} (hz0 : z0 ∈ qkzDomain q μ p r)
    (I : flatSectionOnLattice p (qkzGL hq hμ κ p r) z0) :
    qkzFlatSectionEquiv hq hμ hκ hp r hz0 I = I.1 0 := by rfl

/-- The qKZ monodromy operator `\tilde K_l` acting as a linear endomorphism of the lifted
flat-section space `\Gamma(\mathcal{O}_{z^0})` (Sec. 4.4). -/
noncomputable def qkzFlatSectionMonodromy (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) {κ p : ℂ} (hκ : κ ≠ 0)
    (hp0 : p ≠ 0) {k : ℕ} (hp : p ^ k = 1) (r : ℕ) {z0 : Fin n → ℂ} (hz0 : z0 ∈ qkzDomain q μ p r)
    (l : Fin n) : Module.End ℂ (flatSectionOnLattice p (qkzGL hq hμ κ p r) z0) :=
  flatSectionOnLatticeMonodromy hp0 (isMulShiftInvariant_qkzDomain hp0 r)
    (isMulFlatConnOn_qkz hq hμ hκ hp0 r) hp hz0 l

theorem qkzFlatSectionMonodromy_def (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) {κ p : ℂ} (hκ : κ ≠ 0)
    (hp0 : p ≠ 0) {k : ℕ} (hp : p ^ k = 1) (r : ℕ) {z0 : Fin n → ℂ} (hz0 : z0 ∈ qkzDomain q μ p r)
    (l : Fin n) :
    qkzFlatSectionMonodromy hq hμ hκ hp0 hp r hz0 l =
      flatSectionOnLatticeMonodromy hp0 (isMulShiftInvariant_qkzDomain hp0 r)
        (isMulFlatConnOn_qkz hq hμ hκ hp0 r) hp hz0 l := by rfl

/-- Under `qkzFlatSectionEquiv : \Gamma(\mathcal{O}_{z^0}) ≃ₗ[ℂ] WeightSpace q μ r`, the lattice
monodromy operator `qkzFlatSectionMonodromy` corresponds to `qkzMonodromyOp` at `z0`. -/
theorem qkzFlatSectionEquiv_monodromy_apply (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) {κ p : ℂ}
    (hκ : κ ≠ 0) (hp0 : p ≠ 0) {k : ℕ} (hp : p ^ k = 1) (r : ℕ) {z0 : Fin n → ℂ}
    (hz0 : z0 ∈ qkzDomain q μ p r) (l : Fin n)
    (I : flatSectionOnLattice p (qkzGL hq hμ κ p r) z0) :
    qkzFlatSectionEquiv hq hμ hκ hp0 r hz0
        (qkzFlatSectionMonodromy hq hμ hκ hp0 hp r hz0 l I) =
      qkzMonodromyOp hq hμ κ p k r l z0 (qkzFlatSectionEquiv hq hμ hκ hp0 r hz0 I) := by
  have hz_eq : (fun i : Fin n ↦ p ^ (0 : ℤ) * z0 i) = z0 := by ext i; simp
  change (mulMonodromy p k (qkzGL hq hμ κ p r) l (fun i ↦ p ^ (0 : ℤ) * z0 i) :
      Module.End ℂ (WeightSpace q μ r)) (I.1 0) = _
  rw [hz_eq, ← qkzMonodromyGL_def, qkzMonodromyGL_coe_of_mem hq hμ hκ hp0 k r l hz0]
  rfl

/-- The qKZ monodromy operators restricted to `\Gamma(\mathcal{O}_{z^0})` pairwise commute
(Sec. 4.4). -/
theorem qkzFlatSectionMonodromy_comm (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) {κ p : ℂ} (hκ : κ ≠ 0)
    (hp0 : p ≠ 0) {k : ℕ} (hp : p ^ k = 1) (r : ℕ) {z0 : Fin n → ℂ} (hz0 : z0 ∈ qkzDomain q μ p r)
    (l m : Fin n) :
    Commute (qkzFlatSectionMonodromy hq hμ hκ hp0 hp r hz0 l)
      (qkzFlatSectionMonodromy hq hμ hκ hp0 hp r hz0 m) :=
  flatSectionOnLatticeMonodromy_comm hp0 (isMulShiftInvariant_qkzDomain hp0 r)
    (isMulFlatConnOn_qkz hq hμ hκ hp0 r) hp hz0 l m

/-- Resonant specialization of `qkzFlatSectionMonodromy_comm` for a primitive `k`-th root of unity
`p` (Sec. 4.4). -/
theorem qkzFlatSectionMonodromy_comm_of_isPrimitiveRoot (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) {κ p : ℂ}
    (hκ : κ ≠ 0) {k : ℕ} (hp : IsPrimitiveRoot p k) (hk : k ≠ 0) (r : ℕ) {z0 : Fin n → ℂ}
    (hz0 : z0 ∈ qkzDomain q μ p r) (l m : Fin n) :
    Commute (qkzFlatSectionMonodromy hq hμ hκ (hp.ne_zero hk) hp.pow_eq_one r hz0 l)
      (qkzFlatSectionMonodromy hq hμ hκ (hp.ne_zero hk) hp.pow_eq_one r hz0 m) :=
  qkzFlatSectionMonodromy_comm hq hμ hκ (hp.ne_zero hk) hp.pow_eq_one r hz0 l m

end QKZMonodromy

end

end Papers.arxiv_2609_17742
