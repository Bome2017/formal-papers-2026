module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinmoy Datta, Tiasa Dutta, Trygve Johnsen,
   "Towards the characterization of minimum weight codewords of Schubert codes",
   arXiv:2603.14247 (v2), https://arxiv.org/abs/2603.14247v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Grassmannian.SchubertVariety
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Enumeration Bounds and Step Indices for Schubert Subvarieties

Formalizes Subsection 3.1 (`\label{schen}`, `\label{schen1}`(a))
and the core combinatorial index operations of Definition `\label{def1}` (a)–(d) from Datta,
Dutta, and Johnsen, *Towards the characterization of minimum weight codewords of Schubert codes*,
`arXiv:2603.14247v2`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_14247

open scoped Finset Grassmannian

private lemma strictMono_fin_of_succ {ℓ m : ℕ} (f : Fin ℓ → Fin m)
    (h : ∀ j : ℕ, ∀ hj : j + 1 < ℓ,
      (f ⟨j, Nat.lt_of_succ_lt hj⟩ : ℕ) < (f ⟨j + 1, hj⟩ : ℕ)) : StrictMono f := by
  cases ℓ with
  | zero => intro i; exact i.elim0
  | succ _ =>
    exact Fin.strictMono_iff_lt_succ.2 fun i ↦ Fin.lt_def.mpr (h i.1 (Nat.succ_lt_succ i.isLt))

private lemma sum_ite_gt_eq_sub {ℓ k : ℕ} (hk : k + 1 < ℓ) :
    ℓ - (k + 1) = ∑ i : Fin ℓ, if (i : ℕ) ≤ k then 0 else 1 := by
  have hset : (Finset.univ.filter fun i : Fin ℓ ↦ k < (i : ℕ)) =
      Finset.Ioi ⟨k, Nat.lt_of_succ_lt hk⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, Fin.lt_def]
  rw [show ℓ - (k + 1) = ℓ - 1 - k by omega, ← Fin.card_Ioi ⟨k, Nat.lt_of_succ_lt hk⟩,
    ← hset, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) ≤ k <;> simp [hi, Nat.lt_of_not_ge]

/-! ### 1. Enumeration and Upper Bound (Subsection 3.1) -/

section Enumeration

/-- Equation `\label{schen}`: `|Ω_α(b)| = ∑_{β ≤ α} |K|^{δ(β)}`. -/
theorem card_schubertSubvariety_eq_sum {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) :
    Nat.card (Grassmannian.schubertSubvariety b α) =
      ∑ β ∈ Finset.Iic α, Fintype.card K ^ Grassmannian.schubertDim β :=
  Grassmannian.natCard_schubertSubvariety b α

private def initEmb {n m : ℕ} (β : Fin (n + 2) ↪o Fin m) : Fin (n + 1) ↪o Fin m :=
  OrderEmbedding.ofStrictMono (fun i ↦ β i.castSucc)
    fun _ _ h ↦ β.strictMono (Fin.castSucc_lt_castSucc_iff.mpr h)

private lemma initEmb_apply {n m : ℕ} (β : Fin (n + 2) ↪o Fin m) (i : Fin (n + 1)) :
    initEmb β i = β i.castSucc := rfl

private def snocEmb {n m : ℕ} (γ : Fin (n + 1) ↪o Fin m) (x : Fin m)
    (hx : γ (Fin.last n) < x) : Fin (n + 2) ↪o Fin m :=
  OrderEmbedding.ofStrictMono (Fin.snoc γ x) fun i j hij ↦ by
    induction i using Fin.lastCases with
    | last => exact absurd hij (not_lt_of_ge (Fin.le_last j))
    | cast i' =>
      induction j using Fin.lastCases with
      | last => simpa using lt_of_le_of_lt (γ.monotone (Fin.le_last i')) hx
      | cast j' => simpa using γ.strictMono (Fin.castSucc_lt_castSucc_iff.mp hij)

private lemma snocEmb_castSucc {n m : ℕ} (γ : Fin (n + 1) ↪o Fin m) (x : Fin m)
    (hx : γ (Fin.last n) < x) (i : Fin (n + 1)) : snocEmb γ x hx i.castSucc = γ i :=
  Fin.snoc_castSucc (α := fun _ ↦ Fin m) x γ i

private lemma snocEmb_last {n m : ℕ} (γ : Fin (n + 1) ↪o Fin m) (x : Fin m)
    (hx : γ (Fin.last n) < x) : snocEmb γ x hx (Fin.last (n + 1)) = x :=
  Fin.snoc_last (α := fun _ ↦ Fin m) x γ

private lemma sum_Ioc_pow_lt {q : ℝ} (hq : 1 < q) {a b : ℕ} (hab : a < b) :
    ∑ x ∈ Finset.Ioc a b, q ^ (x + 1) < (q / (q - 1)) * q ^ (b + 1) := by
  have hIoc : ∑ x ∈ Finset.Ioc a b, q ^ (x + 1) =
      ∑ j ∈ Finset.range (b - a), q ^ (a + 2) * q ^ j :=
    Finset.sum_bij (fun x _ ↦ x - (a + 1))
      (fun x hx ↦ Finset.mem_range.mpr (by have := Finset.mem_Ioc.mp hx; omega))
      (fun x₁ hx₁ x₂ hx₂ h ↦ by
        have := Finset.mem_Ioc.mp hx₁; have := Finset.mem_Ioc.mp hx₂; omega)
      (fun j hj ↦ ⟨a + 1 + j, Finset.mem_Ioc.mpr
        ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
      (fun x hx ↦ by have := Finset.mem_Ioc.mp hx; rw [← pow_add]; congr 1; omega)
  rw [hIoc, ← Finset.mul_sum, geom_sum_eq hq.ne']
  refine (mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_right (sub_one_lt (q ^ (b - a))) (sub_pos.mpr hq))
    (pow_pos (zero_lt_one.trans hq) (a + 2))).trans_eq ?_
  rw [mul_div_assoc', ← pow_add, show a + 2 + (b - a) = 1 + (b + 1) by omega,
    pow_add, pow_one, mul_div_right_comm]

private lemma sum_fin_one_lt {m : ℕ} {q : ℝ} (hq : 1 < q) (α : Fin 1 ↪o Fin m) :
    ∑ β ∈ Finset.Iic α, q ^ (∑ i : Fin 1, ((β i : ℕ) + 1)) <
      (q / (q - 1)) ^ 1 * q ^ (∑ i : Fin 1, ((α i : ℕ) + 1)) := by
  have hsum : ∑ β ∈ Finset.Iic α, q ^ (∑ i : Fin 1, ((β i : ℕ) + 1)) =
      ∑ t ∈ Finset.range ((α 0 : ℕ) + 1), q * q ^ t :=
    Finset.sum_bij (fun β _ ↦ (β 0 : ℕ))
      (fun β hβ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Iic.mp hβ 0)))
      (fun _ _ _ _ h ↦ DFunLike.ext _ _ fun i ↦ by fin_cases i; exact Fin.ext h)
      (fun t ht ↦ ⟨OrderEmbedding.ofStrictMono
          (fun _ ↦ ⟨t, Nat.lt_of_lt_of_le (Finset.mem_range.mp ht) (α 0).isLt⟩)
          (fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij),
        Finset.mem_Iic.mpr fun i ↦ by
          fin_cases i; exact Nat.le_of_lt_succ (Finset.mem_range.mp ht), rfl⟩)
      (fun _ _ ↦ by simp [pow_succ'])
  rw [hsum, ← Finset.mul_sum, geom_sum_eq hq.ne', Fin.sum_univ_one]
  refine (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (sub_one_lt _) (sub_pos.mpr hq))
    (zero_lt_one.trans hq)).trans_eq ?_
  rw [pow_one, mul_div_assoc', div_mul_eq_mul_div]

/-- Lemma `\label{lem:ineq}` (all `1 ≤ ℓ`, `q > 1`):
`∑_{β ≤ α} q^{∑ (β_i + 1)} < (q / (q - 1))^ℓ * q^{∑ (α_i + 1)}`. -/
theorem sum_pow_sum_Iic_lt {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) {q : ℝ} (hq : 1 < q)
    (α : Fin ℓ ↪o Fin m) :
    ∑ β ∈ Finset.Iic α, q ^ (∑ i : Fin ℓ, ((β i : ℕ) + 1)) <
      (q / (q - 1)) ^ ℓ * q ^ (∑ i : Fin ℓ, ((α i : ℕ) + 1)) := by
  induction ℓ with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact sum_fin_one_lt hq α
    | succ k =>
      have ih' := ih (Nat.succ_pos k) (initEmb α); have hq0 : 0 < q := zero_lt_one.trans hq
      have heq : ∑ β ∈ Finset.Iic α, q ^ (∑ i : Fin (k + 2), ((β i : ℕ) + 1)) =
          ∑ γ ∈ Finset.Iic (initEmb α), q ^ (∑ i : Fin (k + 1), ((γ i : ℕ) + 1)) *
            ∑ x ∈ Finset.Ioc (γ (Fin.last k) : ℕ) (α (Fin.last (k + 1)) : ℕ), q ^ (x + 1) := by
        have hbij : ∑ β ∈ Finset.Iic α, q ^ (∑ i : Fin (k + 2), ((β i : ℕ) + 1)) =
            ∑ p ∈ (Finset.Iic (initEmb α)).sigma
                (fun γ ↦ Finset.Ioc (γ (Fin.last k) : ℕ) (α (Fin.last (k + 1)) : ℕ)),
              q ^ (∑ i : Fin (k + 1), ((p.1 i : ℕ) + 1)) * q ^ (p.2 + 1) := by
          refine Finset.sum_bij
            (fun β _ ↦ ⟨initEmb β, (β (Fin.last (k + 1)) : ℕ)⟩)
            (fun β hβ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_Iic.mpr fun i ↦ Finset.mem_Iic.mp hβ _,
              Finset.mem_Ioc.mpr ⟨Fin.lt_def.mp (β.strictMono
                (Fin.castSucc_lt_last (Fin.last k))), Finset.mem_Iic.mp hβ _⟩⟩)
            (fun β₁ _ β₂ _ h ↦ DFunLike.ext _ _ fun i ↦ by
              induction i using Fin.lastCases with
              | last => exact Fin.ext (eq_of_heq (Sigma.ext_iff.mp h).2)
              | cast i' => exact congr_fun (congr_arg DFunLike.coe (Sigma.ext_iff.mp h).1) i')
            (fun ⟨γ, x⟩ hp ↦ by
              rcases Finset.mem_sigma.mp hp with ⟨hγ, hx⟩
              have hxm : x < m := lt_of_le_of_lt (Finset.mem_Ioc.mp hx).2
                (α (Fin.last (k + 1))).isLt
              have hlt : γ (Fin.last k) < ⟨x, hxm⟩ := Fin.lt_def.mpr (Finset.mem_Ioc.mp hx).1
              refine ⟨snocEmb γ ⟨x, hxm⟩ hlt, Finset.mem_Iic.mpr fun i ↦
                Fin.le_iff_val_le_val.mpr ?_, ?_⟩
              · induction i using Fin.lastCases with
                | last => rw [snocEmb_last]; exact (Finset.mem_Ioc.mp hx).2
                | cast i' => rw [snocEmb_castSucc]; exact Finset.mem_Iic.mp hγ i'
              · have h1 : initEmb (snocEmb γ ⟨x, hxm⟩ hlt) = γ :=
                  DFunLike.ext _ _ fun i ↦ snocEmb_castSucc γ ⟨x, hxm⟩ hlt i
                have h2 : (snocEmb γ ⟨x, hxm⟩ hlt (Fin.last (k + 1)) : ℕ) = x := by
                  rw [snocEmb_last]
                exact Sigma.ext h1 (heq_of_eq h2))
            (fun β _ ↦ by rw [Fin.sum_univ_castSucc, pow_add]; rfl)
        rw [hbij, Finset.sum_sigma]
        refine Finset.sum_congr rfl fun γ _ ↦ by dsimp only; rw [← Finset.mul_sum]
      have hsub : ∀ γ ∈ Finset.Iic (initEmb α),
          q ^ (∑ i : Fin (k + 1), ((γ i : ℕ) + 1)) *
            ∑ x ∈ Finset.Ioc (γ (Fin.last k) : ℕ) (α (Fin.last (k + 1)) : ℕ), q ^ (x + 1) <
          q ^ (∑ i : Fin (k + 1), ((γ i : ℕ) + 1)) *
            ((q / (q - 1)) * q ^ ((α (Fin.last (k + 1)) : ℕ) + 1)) := fun γ hγ ↦
        mul_lt_mul_of_pos_left (sum_Ioc_pow_lt hq (lt_of_le_of_lt
          (Finset.mem_Iic.mp hγ (Fin.last k)) (α.strictMono (Fin.castSucc_lt_last _))))
          (pow_pos hq0 _)
      have hstep := Finset.sum_lt_sum_of_nonempty ⟨initEmb α, Finset.mem_Iic.mpr le_rfl⟩ hsub
      rw [← heq, ← Finset.sum_mul] at hstep
      refine hstep.trans ((mul_lt_mul_of_pos_right ih'
        (mul_pos (div_pos hq0 (sub_pos.mpr hq)) (pow_pos hq0 _))).trans_eq ?_)
      rw [Fin.sum_univ_castSucc (n := k + 1) (fun i ↦ (α i : ℕ) + 1)]
      simp_rw [initEmb_apply]; rw [pow_add, pow_succ (q / (q - 1)) (k + 1)]; ring

/-- Zero-based coordinate-sum form of Lemma `\label{lem:ineq}`. -/
theorem sum_pow_sum_val_Iic_lt {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) {q : ℝ} (hq : 1 < q)
    (α : Fin ℓ ↪o Fin m) :
    ∑ β ∈ Finset.Iic α, q ^ (∑ i : Fin ℓ, (β i : ℕ)) <
      (q / (q - 1)) ^ ℓ * q ^ (∑ i : Fin ℓ, (α i : ℕ)) := by
  have hlt := sum_pow_sum_Iic_lt hℓ hq α
  have hrew : ∀ γ : Fin ℓ ↪o Fin m,
      q ^ (∑ i : Fin ℓ, ((γ i : ℕ) + 1)) = q ^ (∑ i : Fin ℓ, (γ i : ℕ)) * q ^ ℓ :=
    fun γ ↦ by simp [Finset.sum_add_distrib, pow_add]
  simp_rw [hrew, ← Finset.sum_mul] at hlt
  exact lt_of_mul_lt_mul_right (hlt.trans_eq (by ring)) (pow_pos (zero_lt_one.trans hq) ℓ).le

private lemma sum_fin_val_add_one_eq (ℓ : ℕ) :
    (∑ i : Fin ℓ, ((i : ℕ) + 1)) = ℓ * (ℓ + 1) / 2 := by
  induction ℓ with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
    have h2 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
    have h3 : 2 * ((k + 1) * (k + 1 + 1) / 2) = (k + 1) * (k + 1 + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (k + 1)))
    have hmul : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    omega

/-- Schubert-dimension form of Lemma `\label{lem:ineq}` for arbitrary `q > 1` and `1 ≤ ℓ`. -/
theorem sum_pow_schubertDim_Iic_lt {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) {q : ℝ} (hq : 1 < q)
    (α : Fin ℓ ↪o Fin m) :
    ∑ β ∈ Finset.Iic α, q ^ Grassmannian.schubertDim β <
      (q / (q - 1)) ^ ℓ * q ^ Grassmannian.schubertDim α := by
  have hlt := sum_pow_sum_Iic_lt hℓ hq α
  have hrew : ∀ γ : Fin ℓ ↪o Fin m, q ^ (∑ i : Fin ℓ, ((γ i : ℕ) + 1)) =
      q ^ Grassmannian.schubertDim γ * q ^ (ℓ * (ℓ + 1) / 2) := fun γ ↦ by
    have hle : ℓ * (ℓ + 1) / 2 ≤ ∑ i : Fin ℓ, ((γ i : ℕ) + 1) :=
      sum_fin_val_add_one_eq ℓ ▸ Finset.sum_le_sum fun i _ ↦
        Nat.succ_le_succ (Grassmannian.val_le_orderEmbedding_apply γ i)
    rw [← pow_add, Grassmannian.schubertDim_eq_sum_add_one_sub, Nat.sub_add_cancel hle]
  simp_rw [hrew, ← Finset.sum_mul] at hlt
  exact lt_of_mul_lt_mul_right (hlt.trans_eq (by ring)) (pow_pos (zero_lt_one.trans hq) _).le

/-- Proposition `\label{upp}` (all `1 ≤ ℓ`): `|Ω_α(b)| < (q / (q - 1))^ℓ * q^{δ(α)}`. -/
theorem natCard_schubertSubvariety_lt_pow_mul_pow_schubertDim {K V : Type*} [Field K]
    [Fintype K] [AddCommGroup V] [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (hℓ : 1 ≤ ℓ) (α : Fin ℓ ↪o Fin m) :
    (Nat.card (Grassmannian.schubertSubvariety b α) : ℝ) <
      ((Fintype.card K : ℝ) / ((Fintype.card K : ℝ) - 1)) ^ ℓ *
        (Fintype.card K : ℝ) ^ Grassmannian.schubertDim α := by
  rw [Grassmannian.natCard_schubertSubvariety b α]; push_cast
  exact sum_pow_schubertDim_Iic_lt hℓ (Nat.one_lt_cast.mpr Fintype.one_lt_card) α

/-- Remark `\label{schen1}` (a): grouping `|Ω_α(b)|` by Schubert cell dimension. -/
theorem natCard_schubertSubvariety_eq_sum_dimCount {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) :
    Nat.card (Grassmannian.schubertSubvariety b α) =
      ∑ i ∈ Finset.range (Grassmannian.schubertDim α + 1),
        #{β ∈ Finset.Iic α | Grassmannian.schubertDim β = i} * Fintype.card K ^ i := by
  rw [Grassmannian.natCard_schubertSubvariety,
    ← Finset.sum_fiberwise_of_maps_to (g := Grassmannian.schubertDim) (s := Finset.Iic α)
      (t := Finset.range (Grassmannian.schubertDim α + 1)) fun β hβ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Grassmannian.schubertDim_mono (Finset.mem_Iic.mp hβ)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_congr rfl (fun β hβ ↦ by rw [(Finset.mem_filter.mp hβ).2]),
    Finset.sum_const, smul_eq_mul]

end Enumeration

/-! ### 2. Consecutive Gaps, Step Predecessor `α'`, and Truncation `\widecheck{α}` -/

section StepIndices

/-- An index `α : Fin ℓ ↪o Fin m` is consecutive if `α_{j+1} = α_j + 1` for all `j + 1 < ℓ`. -/
def IsConsecutive {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) : Prop :=
  ∀ j : Fin ℓ, ∀ hj : (j : ℕ) + 1 < ℓ, (α ⟨(j : ℕ) + 1, hj⟩ : ℕ) = (α j : ℕ) + 1

/-- Definitional unfolding of `IsConsecutive`. -/
theorem isConsecutive_def {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) :
    IsConsecutive α ↔
      ∀ j : Fin ℓ, ∀ hj : (j : ℕ) + 1 < ℓ, (α ⟨(j : ℕ) + 1, hj⟩ : ℕ) = (α j : ℕ) + 1 :=
  Iff.rfl

/-- Characterization of non-consecutiveness via a gap of size at least `2`. -/
theorem not_isConsecutive_iff {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) :
    ¬ IsConsecutive α ↔
      ∃ j : Fin ℓ, ∃ hj : (j : ℕ) + 1 < ℓ, (α j : ℕ) + 2 ≤ (α ⟨(j : ℕ) + 1, hj⟩ : ℕ) := by
  rw [isConsecutive_def]; push Not
  refine exists_congr fun j ↦ exists_congr fun hj ↦ ⟨fun hne ↦ ?_, fun hle ↦ by omega⟩
  have hlt := Fin.lt_def.mp (α.strictMono
    (Fin.lt_def.mpr (Nat.lt_succ_self j.1) : j < ⟨(j : ℕ) + 1, hj⟩))
  omega

/-- Any non-consecutive Schubert index `α : Fin ℓ ↪o Fin m` satisfies `2 ≤ ℓ`. -/
theorem two_le_of_not_isConsecutive {ℓ m : ℕ} {α : Fin ℓ ↪o Fin m}
    (hnc : ¬ IsConsecutive α) : 2 ≤ ℓ := by
  rcases (not_isConsecutive_iff α).mp hnc with ⟨_, hj, _⟩; omega

/-- Any non-consecutive Schubert index `α : Fin ℓ ↪o Fin m` satisfies `ℓ < m`. -/
theorem lt_of_not_isConsecutive {ℓ m : ℕ} {α : Fin ℓ ↪o Fin m}
    (hnc : ¬ IsConsecutive α) : ℓ < m := by
  rcases (not_isConsecutive_iff α).mp hnc with ⟨j, hj, hgap⟩
  have hstrict : StrictMono (fun t : Fin ℓ ↦ (α t : ℕ)) :=
    fun _ _ h ↦ Fin.lt_def.mp (α.strictMono h)
  have h1 := hstrict.add_sub_le_nat (i := ⟨(j : ℕ) + 1, hj⟩) (j := ⟨ℓ - 1, by omega⟩)
    (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
  have := Grassmannian.val_le_orderEmbedding_apply α j
  have := (α ⟨ℓ - 1, by omega⟩).isLt; dsimp at h1; omega

private def gapIndices {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) : Finset ℕ :=
  (Finset.range (ℓ - 1)).filter fun j ↦
    ∃ hj : j + 1 < ℓ, (α ⟨j, Nat.lt_of_succ_lt hj⟩ : ℕ) + 2 ≤ (α ⟨j + 1, hj⟩ : ℕ)

private lemma mem_gapIndices_iff {ℓ m : ℕ} {α : Fin ℓ ↪o Fin m} {j : ℕ} :
    j ∈ gapIndices α ↔
      ∃ hj : j + 1 < ℓ, (α ⟨j, Nat.lt_of_succ_lt hj⟩ : ℕ) + 2 ≤ (α ⟨j + 1, hj⟩ : ℕ) := by
  simp only [gapIndices, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hj, hle⟩ ↦ ⟨by omega, hj, hle⟩⟩

/-- Definition `\label{def1}` (a): largest `0`-based gap `k₀` (`k = k₀ + 1` in `1`-based). -/
def lastGapIndex {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) : ℕ :=
  if h : (gapIndices α).Nonempty then (gapIndices α).max' h else 0

private lemma lastGapIndex_mem {ℓ m : ℕ} {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α) :
    lastGapIndex α ∈ gapIndices α := by
  rcases (not_isConsecutive_iff α).mp hnc with ⟨j, hj, h⟩
  have hne : (gapIndices α).Nonempty := ⟨j.1, mem_gapIndices_iff.mpr ⟨hj, h⟩⟩
  rw [lastGapIndex, dite_eq_left hne]; exact Finset.max'_mem _ hne

/-- When `¬ IsConsecutive α`, `lastGapIndex α + 1 < ℓ`. -/
theorem lastGapIndex_add_one_lt {ℓ m : ℕ} {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α) :
    lastGapIndex α + 1 < ℓ := (mem_gapIndices_iff.mp (lastGapIndex_mem hnc)).1

/-- At `k₀ = lastGapIndex α`, `α` has a gap `(α k₀ : ℕ) + 2 ≤ (α (k₀ + 1) : ℕ)`. -/
theorem gap_at_lastGapIndex {ℓ m : ℕ} {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α) :
    (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 2 ≤
      (α ⟨lastGapIndex α + 1, lastGapIndex_add_one_lt hnc⟩ : ℕ) :=
  (mem_gapIndices_iff.mp (lastGapIndex_mem hnc)).2

/-- Above `lastGapIndex α`, consecutive entries of `α` differ by `1`. -/
theorem succ_eq_add_one_of_lastGapIndex_lt {ℓ m : ℕ} {α : Fin ℓ ↪o Fin m}
    (_hnc : ¬ IsConsecutive α) {j : ℕ} (hj₀ : lastGapIndex α < j) (hj₁ : j + 1 < ℓ) :
    (α ⟨j + 1, hj₁⟩ : ℕ) = (α ⟨j, Nat.lt_of_succ_lt hj₁⟩ : ℕ) + 1 := by
  have hnot : j ∉ gapIndices α := fun hjmem ↦ by
    have hne : (gapIndices α).Nonempty := ⟨j, hjmem⟩
    have : j ≤ lastGapIndex α := by
      rw [lastGapIndex, dite_eq_left hne]; exact Finset.le_max' _ j hjmem
    omega
  rw [mem_gapIndices_iff] at hnot; push Not at hnot
  have := Fin.lt_def.mp (α.strictMono
    (Fin.lt_def.mpr (Nat.lt_succ_self j) : (⟨j, Nat.lt_of_succ_lt hj₁⟩ : Fin ℓ) < ⟨j + 1, hj₁⟩))
  have := hnot hj₁; omega

/-- Above `lastGapIndex α`, `α` increases by `1` at every step from `lastGapIndex α + 1`. -/
theorem apply_eq_of_lastGapIndex_lt {ℓ m : ℕ} {α : Fin ℓ ↪o Fin m}
    (hnc : ¬ IsConsecutive α) {i : Fin ℓ} (hi : lastGapIndex α < (i : ℕ)) :
    (α i : ℕ) = (α ⟨lastGapIndex α + 1, lastGapIndex_add_one_lt hnc⟩ : ℕ) +
      ((i : ℕ) - (lastGapIndex α + 1)) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show lastGapIndex α + 1 ≤ (i : ℕ) by omega)
  have hmain : ∀ d : ℕ, ∀ hd : lastGapIndex α + 1 + d < ℓ,
      (α ⟨lastGapIndex α + 1 + d, hd⟩ : ℕ) =
        (α ⟨lastGapIndex α + 1, lastGapIndex_add_one_lt hnc⟩ : ℕ) + d := by
    intro d; induction d with
    | zero => intro _; rfl
    | succ t ih =>
      intro hd
      have h1 : (lastGapIndex α + 1 + t) + 1 < ℓ := by omega
      have hstep := succ_eq_add_one_of_lastGapIndex_lt hnc (j := lastGapIndex α + 1 + t)
        (by omega) h1
      have heq1 : (⟨lastGapIndex α + 1 + (t + 1), hd⟩ : Fin ℓ) =
          ⟨(lastGapIndex α + 1 + t) + 1, h1⟩ := Fin.ext (by dsimp; omega)
      rw [heq1, hstep, ih (Nat.lt_of_succ_lt h1)]; ring
  have hi_lt := i.isLt
  rw [show i = ⟨lastGapIndex α + 1 + k, by omega⟩ from Fin.ext hk, hmain k (by omega)]
  change _ = _ + (lastGapIndex α + 1 + k - (lastGapIndex α + 1)); omega

/-- Under `(α (ℓ - 1) : ℕ) = m - 1`, `(m - (α_k + 1)) - (ℓ - (k + 1)) = α_{k+1} - α_k - 1`. -/
theorem sub_gap_eq_of_last_eq {ℓ m : ℕ} {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1) :
    (m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)) -
        (ℓ - (lastGapIndex α + 1)) =
      (α ⟨lastGapIndex α + 1, lastGapIndex_add_one_lt hnc⟩ : ℕ) -
        (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) - 1 := by
  have hk₁ := lastGapIndex_add_one_lt hnc; have hℓ := two_le_of_not_isConsecutive hnc
  have heq := apply_eq_of_lastGapIndex_lt hnc (i := ⟨ℓ - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)
    (by change lastGapIndex α < ℓ - 1; omega)
  rw [hlast] at heq
  change m - 1 = (α ⟨lastGapIndex α + 1, hk₁⟩ : ℕ) + (ℓ - 1 - (lastGapIndex α + 1)) at heq
  have := gap_at_lastGapIndex hnc; omega

/-- Exact characterization of `lastGapIndex α = k₀` for non-consecutive `α`. -/
theorem lastGapIndex_eq_iff {ℓ m : ℕ} {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α) (k₀ : ℕ) :
    lastGapIndex α = k₀ ↔
      ∃ hk : k₀ + 1 < ℓ,
        (α ⟨k₀, Nat.lt_of_succ_lt hk⟩ : ℕ) + 2 ≤ (α ⟨k₀ + 1, hk⟩ : ℕ) ∧
        ∀ j, k₀ < j → ∀ hj : j + 1 < ℓ,
          (α ⟨j + 1, hj⟩ : ℕ) = (α ⟨j, Nat.lt_of_succ_lt hj⟩ : ℕ) + 1 := by
  refine ⟨fun h ↦ h ▸ ⟨lastGapIndex_add_one_lt hnc, gap_at_lastGapIndex hnc,
    fun j hj₀ hj₁ ↦ succ_eq_add_one_of_lastGapIndex_lt hnc hj₀ hj₁⟩, ?_⟩
  rintro ⟨hk, hgap, htail⟩
  have hmem := mem_gapIndices_iff.mpr ⟨hk, hgap⟩
  have hle : k₀ ≤ lastGapIndex α := by
    rw [lastGapIndex, dite_eq_left ⟨k₀, hmem⟩]; exact Finset.le_max' _ k₀ hmem
  by_contra! hne
  have hlt : k₀ < lastGapIndex α := lt_of_le_of_ne hle (Ne.symm hne)
  have := gap_at_lastGapIndex hnc
  have := htail (lastGapIndex α) hlt (lastGapIndex_add_one_lt hnc)
  omega

/-- Definition `\label{def1}` (b): `α' : Fin ℓ ↪o Fin (m - 1)` leaving `i ≤ lastGapIndex α`
unchanged and decrementing `i > lastGapIndex α` by `1`. -/
def schubertStepPred {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α) :
    Fin ℓ ↪o Fin (m - 1) :=
  OrderEmbedding.ofStrictMono
    (fun i : Fin ℓ ↦ ⟨if (i : ℕ) ≤ lastGapIndex α then (α i : ℕ) else (α i : ℕ) - 1, by
      have hk₁ := lastGapIndex_add_one_lt hnc
      have hlast := (α ⟨ℓ - 1, by omega⟩).isLt
      split_ifs with hi
      · have hlt := Fin.lt_def.mp (α.strictMono
          (Fin.lt_def.mpr (by change (i : ℕ) < ℓ - 1; omega) : i < ⟨ℓ - 1, by omega⟩))
        omega
      · have := Grassmannian.val_le_orderEmbedding_apply α i
        have := (α i).isLt; omega⟩)
    (strictMono_fin_of_succ _ fun j hj ↦ by
      have hα := Fin.lt_def.mp (α.strictMono
        (Fin.lt_def.mpr (Nat.lt_succ_self j) : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin ℓ) < ⟨j + 1, hj⟩))
      have hv := Grassmannian.val_le_orderEmbedding_apply α ⟨j, Nat.lt_of_succ_lt hj⟩
      have hgap := gap_at_lastGapIndex hnc
      dsimp only; split_ifs with h1 h2 h2
      · exact hα
      · have heq : j = lastGapIndex α := by omega
        subst heq; omega
      · omega
      · change j ≤ _ at hv; omega)

/-- Definitional unfolding of `schubertStepPred`. -/
theorem schubertStepPred_def {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (i : Fin ℓ) :
    (schubertStepPred α hnc i : ℕ) =
      if (i : ℕ) ≤ lastGapIndex α then (α i : ℕ) else (α i : ℕ) - 1 := by rfl

/-- Evaluation of `schubertStepPred` at `i ≤ lastGapIndex α`. -/
@[simp]
theorem schubertStepPred_apply_of_le {ℓ m : ℕ} {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    {i : Fin ℓ} (hi : (i : ℕ) ≤ lastGapIndex α) :
    (schubertStepPred α hnc i : ℕ) = (α i : ℕ) := by
  rw [schubertStepPred_def, ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]

/-- Evaluation of `schubertStepPred` at `lastGapIndex α < i`. -/
@[simp]
theorem schubertStepPred_apply_of_gt {ℓ m : ℕ} {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    {i : Fin ℓ} (hi : lastGapIndex α < (i : ℕ)) :
    (schubertStepPred α hnc i : ℕ) = (α i : ℕ) - 1 := by
  rw [schubertStepPred_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hi))]

/-- Dimension relation `δ(α') + (ℓ - k) = δ(α)` where `k = lastGapIndex α + 1`. -/
theorem schubertDim_schubertStepPred_add {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m)
    (hnc : ¬ IsConsecutive α) :
    Grassmannian.schubertDim (schubertStepPred α hnc) + (ℓ - (lastGapIndex α + 1)) =
      Grassmannian.schubertDim α := by
  rw [Grassmannian.schubertDim_def, Grassmannian.schubertDim_def,
    sum_ite_gt_eq_sub (lastGapIndex_add_one_lt hnc), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hval := Grassmannian.val_le_orderEmbedding_apply α i
  by_cases hi : (i : ℕ) ≤ lastGapIndex α
  · simp [hi]
  · have hgt := Nat.lt_of_not_ge hi
    have h1 := Grassmannian.val_le_orderEmbedding_apply (schubertStepPred α hnc) i
    rw [schubertStepPred_apply_of_gt hnc hgt] at h1 ⊢
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]; omega

/-- Subtraction form of `schubertDim_schubertStepPred_add`. -/
theorem schubertDim_schubertStepPred {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m)
    (hnc : ¬ IsConsecutive α) :
    Grassmannian.schubertDim (schubertStepPred α hnc) =
      Grassmannian.schubertDim α - (ℓ - (lastGapIndex α + 1)) :=
  Nat.eq_sub_of_add_eq (schubertDim_schubertStepPred_add α hnc)

/-- Definition `\label{def1}` (c): truncation `\widecheck{α} : Fin (ℓ - 1) ↪o Fin (m - 1)`. -/
def schubertTrunc {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) : Fin (ℓ - 1) ↪o Fin (m - 1) :=
  OrderEmbedding.ofStrictMono
    (fun i : Fin (ℓ - 1) ↦
      ⟨(α ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le ℓ 1)⟩ : ℕ), by
        have hi := i.isLt
        have h1 := Fin.lt_def.mp (α.strictMono
          (Fin.lt_def.mpr (by change i.1 < ℓ - 1; omega) :
            (⟨i.1, Nat.lt_of_lt_of_le hi (Nat.sub_le ℓ 1)⟩ : Fin ℓ) < ⟨ℓ - 1, by omega⟩))
        have h2 := (α ⟨ℓ - 1, by omega⟩).isLt; omega⟩)
    (fun _ _ hij ↦ Fin.lt_def.mpr (Fin.lt_def.mp (α.strictMono (Fin.lt_def.mpr hij))))

/-- Coordinate value of `schubertTrunc`. -/
@[simp]
theorem val_schubertTrunc {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) (i : Fin (ℓ - 1)) :
    (schubertTrunc α i : ℕ) =
      (α ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le ℓ 1)⟩ : ℕ) := by rfl

/-- Under `α_{ℓ - 1} = m - 1`, `δ(\widecheck{α}) + (m - ℓ) = δ(α)`. -/
theorem schubertDim_schubertTrunc_add_of_last_eq {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ ↪o Fin m)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ : ℕ) = m - 1) :
    Grassmannian.schubertDim (schubertTrunc α) + (m - ℓ) = Grassmannian.schubertDim α := by
  have hℓm := Grassmannian.le_of_orderEmbedding α
  let e : Fin (ℓ - 1 + 1) ≃ Fin ℓ := finCongr (Nat.sub_add_cancel hℓ)
  rw [Grassmannian.schubertDim_def, Grassmannian.schubertDim_def, ← Equiv.sum_comp e,
    Fin.sum_univ_castSucc]
  have he_cast : ∀ i : Fin (ℓ - 1),
      ((α (e i.castSucc) : ℕ) - (e i.castSucc : ℕ)) = ((schubertTrunc α i : ℕ) - (i : ℕ)) :=
    fun i ↦ by rw [val_schubertTrunc]; rfl
  simp_rw [he_cast, show e (Fin.last (ℓ - 1)) = ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ from
    Fin.ext (by simp [e]), hlast]
  change (∑ i : Fin (ℓ - 1), ((schubertTrunc α i : ℕ) - (i : ℕ))) + (m - ℓ) =
    (∑ i : Fin (ℓ - 1), ((schubertTrunc α i : ℕ) - (i : ℕ))) + ((m - 1) - (ℓ - 1))
  omega

/-- Definition `\label{def1}` (d): the `k`-prefix `β^{(k)} : Fin k ↪o Fin m` for `k ≤ ℓ`. -/
def prefixIndex {ℓ m : ℕ} (k : ℕ) (hk : k ≤ ℓ) (β : Fin ℓ ↪o Fin m) : Fin k ↪o Fin m :=
  OrderEmbedding.ofStrictMono (fun i ↦ β (Fin.castLE hk i))
    fun _ _ h ↦ β.strictMono (Fin.lt_def.mpr h)

/-- Coordinate evaluation of `prefixIndex`. -/
@[simp]
theorem prefixIndex_apply {ℓ m : ℕ} (k : ℕ) (hk : k ≤ ℓ) (β : Fin ℓ ↪o Fin m) (i : Fin k) :
    prefixIndex k hk β i = β (Fin.castLE hk i) := by rfl

/-- Monotonicity of `prefixIndex` in the Bruhat order. -/
theorem prefixIndex_mono {ℓ m : ℕ} (k : ℕ) (hk : k ≤ ℓ) {β₁ β₂ : Fin ℓ ↪o Fin m}
    (h : β₁ ≤ β₂) : prefixIndex k hk β₁ ≤ prefixIndex k hk β₂ := fun i ↦ h (Fin.castLE hk i)

end StepIndices

end Papers.arxiv_2603_14247
