module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Pabbaraju, "Optimal Unambiguous DNFs
   and Alon-Saks-Seymour", arXiv:2608.02533, https://arxiv.org/abs/2608.02533. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02533.CyclicFourier
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Computability.Communication.Protocol
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Gadget Lifting and Communication Complexity Separations

Formalization of **Theorem 2** (`thm:constant-gadget-lifting`, `intro.tex:95-101`,
`lifting.tex:18`), **Corollary 4.1** (`corollary:communication-separation`, `lifting.tex:22-28`),
and **Corollary 4.2** (`corollary:log-rank`, `lifting.tex:32-38`) of Chirag Pabbaraju,
*Optimal Unambiguous DNFs and Alon-Saks-Seymour* (`arXiv:2608.02533`).

## Main results

* `cov0_liftedPabbarajuZMod_ge`: `log Cov₀(liftedPabbarajuZMod n) ≥ (log(1/ρ) / 5000) * n²` for
  all `n ≥ 88`.
* `thm_constant_gadget_lifting` (`thm:constant-gadget-lifting`): constant-size 3-bit cyclic gadget
  lifting lower bound `log Cov₀(f ∘ g^(n²)) ≥ c * n²`.
* `par1_liftFun_le_two_pow`: general unambiguous lifting upper bound
  `Par₁(f ∘ g^m) ≤ 2^((k + 1) * UC₁(f))`.
* `corollary_communication_separation` (`corollary:communication-separation`): `Par₁(h) ≤ 2^(44n)`
  and `log Cov₀(h) ≥ c * n²` for `h = liftedPabbaraju n`.
* `commRank_le_par1` & `le_commRank_liftedPabbarajuZMod`: `n ≤ rank(h) ≤ Par₁(h)`.
* `corollary_log_rank` (`corollary:log-rank`): quadratic log-rank separation
  `D(h) ≥ c * (log rank(h))²` with unbounded `rank(h)`.
-/

public section

open Finset Cslib Cslib.Logic.PL Cslib.Communication Cslib.Communication.Nondeterministic
  Cslib.QueryComplexity

namespace Papers.arxiv_2608_02533

/-! ### Theorem 2: Constant-gadget lifting (`lifting.tex:18, 250-302`) -/

section ConstantGadgetLiftingTheorem

/-- Covering-number lower bound for `liftedPabbarajuZMod`: every `0`-rectangle cover of `h` has
size at least `ρ^(-n² / 5000)`. -/
theorem cov0_liftedPabbarajuZMod_ge {n : ℕ} (hn : 88 ≤ n) {r : ℕ}
    (hr : cov0 (liftedPabbarajuZMod n (by omega)) ≤ r) :
    ((n : ℝ) ^ 2 / 5000) * Real.log (1 / specRho) ≤ Real.log (r : ℝ) := by
  classical
  obtain ⟨C, hC⟩ := (coverNumberFun_le_iff (z := false)).mp hr
  have hC' := isCover_fun_iff.mp hC
  let diagSet (i : Fin r) : Finset (ZModDomain n) :=
    Finset.univ.filter fun x : ZModDomain n => x ∈ (C i).1 ∧ x ∈ (C i).2
  have hdiag_indep : ∀ i : Fin r,
      ∀ x ∈ diagSet i, ∀ y ∈ diagSet i, liftedPabbarajuZMod n (by omega) x y = false := by
    intro i x hx y hy
    exact hC'.1 i x trivial (Finset.mem_filter.mp hx).2.1 y trivial (Finset.mem_filter.mp hy).2.2
  have hcover_all : (Finset.univ : Finset (ZModDomain n)) ⊆ Finset.univ.biUnion diagSet := by
    intro x _
    have hxx : liftedPabbarajuZMod n (by omega) x x = false :=
      liftedPabbarajuZMod_self (by omega) x
    obtain ⟨i, hx1, hx2⟩ := hC'.2 x trivial x trivial hxx
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx1, hx2⟩⟩
  have hcard_le : (Fintype.card (ZModDomain n) : ℝ) ≤
      (r : ℝ) * (specRho ^ ((n : ℝ) ^ 2 / 5000) * (Fintype.card (ZModDomain n) : ℝ)) := by
    have hnat : Fintype.card (ZModDomain n) ≤ ∑ i : Fin r, (diagSet i).card :=
      (Finset.card_le_card hcover_all).trans Finset.card_biUnion_le
    calc (Fintype.card (ZModDomain n) : ℝ)
        ≤ ∑ i : Fin r, ((diagSet i).card : ℝ) := by exact_mod_cast hnat
      _ ≤ ∑ _i : Fin r, (specRho ^ ((n : ℝ) ^ 2 / 5000) * (Fintype.card (ZModDomain n) : ℝ)) :=
          Finset.sum_le_sum fun i _ => indepSet_liftedPabbarajuZMod_le hn (diagSet i)
            (hdiag_indep i)
      _ = (r : ℝ) * (specRho ^ ((n : ℝ) ^ 2 / 5000) * (Fintype.card (ZModDomain n) : ℝ)) := by
          simp
  have hNpos : (0 : ℝ) < (Fintype.card (ZModDomain n) : ℝ) := by
    have : 0 < Fintype.card (ZModDomain n) := Fintype.card_pos
    exact_mod_cast this
  have h1_le : (1 : ℝ) ≤ (r : ℝ) * specRho ^ ((n : ℝ) ^ 2 / 5000) := by
    have h' : (1 : ℝ) * (Fintype.card (ZModDomain n) : ℝ) ≤
        ((r : ℝ) * specRho ^ ((n : ℝ) ^ 2 / 5000)) * (Fintype.card (ZModDomain n) : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right h' hNpos
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    by_contra hle
    push Not at hle
    have hr0 : (r : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg r)
    rw [hr0, zero_mul] at h1_le
    linarith
  have hpow_pos : 0 < specRho ^ ((n : ℝ) ^ 2 / 5000) := Real.rpow_pos_of_pos specRho_pos _
  have hinv_le : (1 / specRho) ^ ((n : ℝ) ^ 2 / 5000) ≤ (r : ℝ) := by
    rw [one_div, Real.inv_rpow specRho_pos.le, inv_le_comm₀ hpow_pos hr_pos]
    exact (inv_le_iff_one_le_mul₀ hr_pos).mpr (by linarith)
  have hinv_pos : 0 < 1 / specRho := one_div_pos.mpr specRho_pos
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hinv_pos _) hinv_le
  rwa [Real.log_rpow hinv_pos] at hlog

private theorem cov0_comp_equiv_le {X X' Y Y' : Type*} (eX : X' ≃ X) (eY : Y' ≃ Y)
    (h : X → Y → Bool) :
    cov0 (fun x' y' => h (eX x') (eY y')) ≤ cov0 h := by
  rw [le_coverNumberFun_iff]
  intro r C hC
  have hC' := isCover_fun_iff.mp hC
  let C' : Fin r → Set X' × Set Y' := fun i => (eX ⁻¹' (C i).1, eY ⁻¹' (C i).2)
  have hcov : IsCover false (fun x' y' b => h (eX x') (eY y') = b) Set.univ Set.univ C' := by
    rw [isCover_fun_iff]
    exact ⟨fun i x' _ hx y' _ hy => hC'.1 i (eX x') trivial hx (eY y') trivial hy,
      fun x' _ y' _ hg => hC'.2 (eX x') trivial (eY y') trivial hg⟩
  simpa using hcov.coverNumberFun_le

/-- Equivalence invariance of `cov0`. -/
theorem cov0_comp_equiv {X X' Y Y' : Type*} (eX : X' ≃ X) (eY : Y' ≃ Y) (h : X → Y → Bool) :
    cov0 (fun x' y' => h (eX x') (eY y')) = cov0 h := by
  refine le_antisymm (cov0_comp_equiv_le eX eY h) ?_
  have hback := cov0_comp_equiv_le eX.symm eY.symm (fun x' y' => h (eX x') (eY y'))
  simpa using hback

private theorem par1_comp_equiv_le {X X' Y Y' : Type*} (eX : X' ≃ X) (eY : Y' ≃ Y)
    (h : X → Y → Bool) :
    par1 (fun x' y' => h (eX x') (eY y')) ≤ par1 h := by
  refine le_partitionCoverNumber_iff.mpr fun r C hC => ?_
  let C' : Fin r → Set X' × Set Y' := fun i => (eX ⁻¹' (C i).1, eY ⁻¹' (C i).2)
  have hpart : IsPartitionCover true (fun x' y' b => h (eX x') (eY y') = b)
      Set.univ Set.univ C' :=
    ⟨fun i x' _ hx y' _ hy => hC.1 i (eX x') trivial hx (eY y') trivial hy,
     fun x' _ y' _ hne => hC.2 (eX x') trivial (eY y') trivial hne⟩
  have hle : partitionCoverNumber true (fun x' y' b => h (eX x') (eY y') = b)
      Set.univ Set.univ ≤ r := by
    simpa using hpart.partitionCoverNumber_le
  exact hle

/-- Equivalence invariance of `par1`. -/
theorem par1_comp_equiv {X X' Y Y' : Type*} (eX : X' ≃ X) (eY : Y' ≃ Y) (h : X → Y → Bool) :
    par1 (fun x' y' => h (eX x') (eY y')) = par1 h := by
  refine le_antisymm (par1_comp_equiv_le eX eY h) ?_
  have hback := par1_comp_equiv_le eX.symm eY.symm (fun x' y' => h (eX x') (eY y'))
  simpa using hback

/-- `cov0 h` is finite for any two-party function on finite domains. -/
theorem cov0_ne_top_of_finite {X Y : Type*} [Finite X] [Finite Y] (h : X → Y → Bool) :
    cov0 h ≠ ⊤ := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  let C : X × Y → Set X × Set Y := fun p =>
    if h p.1 p.2 = false then ({p.1}, {p.2}) else (∅, ∅)
  have hcov : IsCover false (fun x y b => h x y = b) Set.univ Set.univ C := by
    rw [isCover_fun_iff]
    refine ⟨fun p x _ hx y _ hy => ?_, fun x _ y _ hxy => ?_⟩
    · simp only [C] at hx hy
      split_ifs at hx hy with hp
      · rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
        exact hp
      · exact False.elim hx
    · exact ⟨(x, y), by simp [C, hxy], by simp [C, hxy]⟩
  have hle : cov0 h ≤ (Fintype.card (X × Y) : ℕ∞) := hcov.coverNumberFun_le
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle

/-- **Theorem 2 (`thm:constant-gadget-lifting`, `intro.tex:95-101`, `lifting.tex:18`)**:
Using the 3-bit cyclic gadget `g = cyclicGadget`, for every `n ≥ 88`, the lifted communication
problem `h = pabbarajuFun n ∘ g^(n²)` satisfies `log Cov₀(h) ≥ c * n²` for the explicit positive
constant `c = log(1 / ρ) / 5000 > 0`. -/
theorem thm_constant_gadget_lifting :
    ∃ (g : BitString 3 → BitString 3 → Bool) (c : ℝ),
      0 < c ∧
      ∀ (n : ℕ) (hn : 88 ≤ n),
        let h := liftFun (pabbarajuFun n (by omega)) g
        c * (n : ℝ) ^ 2 ≤ Real.log ((cov0 h).toNat : ℝ) := by
  refine ⟨cyclicGadget, Real.log (1 / specRho) / 5000, ?_, fun n hn => ?_⟩
  · have h1 : 1 < 1 / specRho := (one_lt_div specRho_pos).mpr specRho_lt_one
    exact div_pos (Real.log_pos h1) (by norm_num)
  · dsimp only
    let h := liftFun (pabbarajuFun n (by omega)) cyclicGadget
    have hfun : h = fun x y => liftedPabbarajuZMod n (by omega)
        (liftDomainEquiv (n * n) x) (liftDomainEquiv (n * n) y) := by
      funext x y
      rw [liftedPabbarajuZMod_apply]
      rfl
    have hcov_eq : cov0 h = cov0 (liftedPabbarajuZMod n (by omega)) := by
      rw [hfun]
      exact cov0_comp_equiv (liftDomainEquiv (n * n)) (liftDomainEquiv (n * n))
        (liftedPabbarajuZMod n (by omega))
    have hfin : cov0 (liftedPabbarajuZMod n (by omega)) ≠ ⊤ := cov0_ne_top_of_finite _
    have hle : cov0 (liftedPabbarajuZMod n (by omega)) ≤ ((cov0 h).toNat : ℕ∞) := by
      rw [hcov_eq, ENat.natCast_toNat hfin]
    have hlog := cov0_liftedPabbarajuZMod_ge hn hle
    linarith

end ConstantGadgetLiftingTheorem

/-! ### Corollaries 4.1 & 4.2: Communication separation and log-rank (`lifting.tex:20-38`) -/

section CommunicationCorollaries

/-- General upper bound `Par₁(f ∘ gᵐ) ≤ 2^((k + 1) * UC₁(f))` (`lifting.tex:20`). -/
theorem par1_liftFun_le_two_pow {m k : ℕ} (f : BooleanFunction m)
    (g : BitString k → BitString k → Bool) :
    par1 (liftFun f g) ≤ (2 ^ ((k + 1) * unambiguousOneCertComplexity f) : ℕ) := by
  classical
  obtain ⟨φ, hunamb, heval, hw⟩ := exists_unambiguousDNF_width_le f
  set u := unambiguousOneCertComplexity f
  let satIdx : Finset (Fin φ.length) :=
    Finset.univ.filter fun i : Fin φ.length => ∃ z : BitString m, (φ[i]).eval z = true
  have hsat_card : satIdx.card ≤ 2 ^ u := card_satisfiable_terms_le_two_pow_width hunamb hw
  let vars (i : Fin φ.length) : Finset (Fin m) := ((φ[i]).map Prod.fst).toFinset
  have hvars_le : ∀ i : Fin φ.length, (vars i).card ≤ u := fun i =>
    (List.toFinset_card_le _).trans
      ((List.length_map _).le.trans ((length_le_dnfWidth (List.getElem_mem _)).trans hw))
  let ι := Σ i : satIdx, (vars i.val → BitString k)
  let rect (p : ι) : Set (Fin m → BitString k) × Set (Fin m → BitString k) :=
    ({x | ∀ v : vars p.1.val, x v.val = p.2 v},
     {y | ∀ l (hl : l ∈ φ[p.1.val]), g (p.2 ⟨l.1,
       List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)⟩) (y l.1) = l.2})
  have hpart : IsPartitionCover true (fun x y b => liftFun f g x y = b)
      Set.univ Set.univ rect := by
    refine ⟨?_, ?_⟩
    · intro ⟨⟨i, _⟩, a⟩ x _ hx y _ hy
      rw [liftFun_apply, ← heval, DNF.eval_eq_true_iff]
      refine ⟨φ[i], List.getElem_mem _, (Term.eval_eq_true_iff _ _).mpr fun l hl => ?_⟩
      have hlv : l.1 ∈ vars i := List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
      have hxa : x l.1 = a ⟨l.1, hlv⟩ := hx ⟨l.1, hlv⟩
      rw [hxa]
      exact hy l hl
    · intro x _ y _ hne
      have hxy : liftFun f g x y = true := by
        cases h : liftFun f g x y
        · exact absurd h hne
        · rfl
      rw [liftFun_apply, ← heval, DNF.eval_eq_true_iff] at hxy
      obtain ⟨t, ht, htx⟩ := hxy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      have hisat : (⟨i, hi⟩ : Fin φ.length) ∈ satIdx :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, htx⟩
      let a : vars ⟨i, hi⟩ → BitString k := fun v => x v.val
      refine ⟨⟨⟨⟨i, hi⟩, hisat⟩, a⟩, ⟨fun _ => rfl, fun l hl =>
        (Term.eval_eq_true_iff _ _).mp htx l hl⟩, ?_⟩
      intro p₂ ⟨hx2, hy2⟩
      have hsat2 : (φ[p₂.1.val]).eval (fun u => g (x u) (y u)) = true := by
        rw [Term.eval_eq_true_iff]
        intro l hl
        have hlv : l.1 ∈ vars p₂.1.val := List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
        rw [hx2 ⟨l.1, hlv⟩]
        exact hy2 l hl
      have hi_eq : p₂.1.val = ⟨i, hi⟩ :=
        hunamb (fun u => g (x u) (y u)) p₂.1.val ⟨i, hi⟩ hsat2 htx
      cases p₂ with
      | mk i₂ a₂ =>
        have hsub : i₂ = ⟨⟨i, hi⟩, hisat⟩ := Subtype.ext hi_eq
        subst hsub
        congr 1
        funext v
        exact (hx2 v).symm
  have hcard : Fintype.card ι ≤ 2 ^ ((k + 1) * u) := by
    calc Fintype.card ι
        = ∑ i : satIdx, Fintype.card (vars i.val → BitString k) := Fintype.card_sigma
      _ = ∑ i : satIdx, (2 ^ k) ^ (vars i.val).card :=
          Finset.sum_congr rfl fun i _ => by simp [BitString]
      _ ≤ ∑ _i : satIdx, (2 ^ k) ^ u := Finset.sum_le_sum fun i _ =>
          Nat.pow_le_pow_right (by positivity) (hvars_le i.val)
      _ = satIdx.card * (2 ^ k) ^ u := by simp
      _ ≤ 2 ^ u * (2 ^ k) ^ u := Nat.mul_le_mul_right _ hsat_card
      _ = 2 ^ ((k + 1) * u) := by rw [← pow_mul, ← pow_add]; ring_nf
  exact hpart.partitionCoverNumber_le.trans (by exact_mod_cast hcard)

/-- `Par₁(h) ≤ 2^(44 * n)` for `liftedPabbaraju n hn`. -/
theorem par1_liftedPabbaraju_le {n : ℕ} (hn : 2 ≤ n) :
    par1 (liftedPabbaraju n hn) ≤ (2 ^ (44 * n) : ℕ) := by
  have hfun : liftedPabbaraju n hn = fun x y =>
      liftFun (pabbarajuFun n hn) cyclicGadget
        (bitStringThreeEquiv (n * n) x) (bitStringThreeEquiv (n * n) y) := by
    funext x y; exact liftedPabbaraju_apply hn x y
  have heq : par1 (liftedPabbaraju n hn) = par1 (liftFun (pabbarajuFun n hn) cyclicGadget) := by
    rw [hfun]
    exact par1_comp_equiv (bitStringThreeEquiv (n * n)) (bitStringThreeEquiv (n * n)) _
  rw [heq]
  have huc : unambiguousOneCertComplexity (pabbarajuFun n hn) ≤ 11 * n :=
    unambiguousOneCertComplexity_le (isUnambiguous_pabbarajuDNF hn) (pabbarajuDNF_eval hn)
      (dnfWidth_pabbarajuDNF_le hn)
  have h1 := par1_liftFun_le_two_pow (pabbarajuFun n hn) cyclicGadget
  have hpow : 2 ^ ((3 + 1) * unambiguousOneCertComplexity (pabbarajuFun n hn)) ≤ 2 ^ (44 * n) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  exact h1.trans (by exact_mod_cast hpow)

/-- `Par₁(liftedPabbarajuZMod n hn) ≤ 2^(44 * n)`. -/
theorem par1_liftedPabbarajuZMod_le {n : ℕ} (hn : 2 ≤ n) :
    par1 (liftedPabbarajuZMod n hn) ≤ (2 ^ (44 * n) : ℕ) := by
  let e := (bitStringThreeEquiv (n * n)).trans (liftDomainEquiv (n * n))
  have hfun : liftedPabbaraju n hn = fun x y => liftedPabbarajuZMod n hn (e x) (e y) := by
    funext x y; exact liftedPabbaraju_eq_zmod hn x y
  have heq : par1 (liftedPabbaraju n hn) = par1 (liftedPabbarajuZMod n hn) := by
    rw [hfun]
    exact par1_comp_equiv e e (liftedPabbarajuZMod n hn)
  rw [← heq]
  exact par1_liftedPabbaraju_le hn

/-- **Corollary 4.1 (`corollary:communication-separation`, `lifting.tex:22-28`)**: For every
`n ≥ 88`, `h = liftedPabbaraju n : {0,1}^{3n²} × {0,1}^{3n²} → {0,1}` satisfies
`Par₁(h) ≤ 2^(44 * n)` and `log Cov₀(h) ≥ (log(1 / ρ) / 5000) * n²`. -/
theorem corollary_communication_separation :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (hn : 88 ≤ n),
        let h := liftedPabbaraju n (by omega)
        par1 h ≤ (2 ^ (44 * n) : ℕ) ∧
          c * (n : ℝ) ^ 2 ≤ Real.log ((cov0 h).toNat : ℝ) := by
  refine ⟨Real.log (1 / specRho) / 5000,
    div_pos (Real.log_pos ((one_lt_div specRho_pos).mpr specRho_lt_one)) (by norm_num),
    fun n hn => ?_⟩
  dsimp only
  refine ⟨par1_liftedPabbaraju_le (by omega), ?_⟩
  let e := (bitStringThreeEquiv (n * n)).trans (liftDomainEquiv (n * n))
  have hfun : liftedPabbaraju n (by omega) =
      fun x y => liftedPabbarajuZMod n (by omega) (e x) (e y) := by
    funext x y; exact liftedPabbaraju_eq_zmod (by omega) x y
  have hcov_eq : cov0 (liftedPabbaraju n (by omega)) = cov0 (liftedPabbarajuZMod n (by omega)) := by
    rw [hfun]
    exact cov0_comp_equiv e e (liftedPabbarajuZMod n (by omega))
  have hfin : cov0 (liftedPabbarajuZMod n (by omega)) ≠ ⊤ := cov0_ne_top_of_finite _
  have hle : cov0 (liftedPabbarajuZMod n (by omega)) ≤
      ((cov0 (liftedPabbaraju n (by omega))).toNat : ℕ∞) := by
    rw [hcov_eq, ENat.natCast_toNat hfin]
  have hlog := cov0_liftedPabbarajuZMod_ge hn hle
  linarith

/-- Real rank of `communicationMatrix ℝ h` is at most `Par₁(h)`. -/
theorem commRank_le_par1 {X Y : Type*} [Finite X] [Fintype Y] (h : X → Y → Bool) {r : ℕ}
    (hr : par1 h ≤ r) : commRank h ≤ r := by
  classical
  have : Fintype X := Fintype.ofFinite X
  obtain ⟨C, hC⟩ := (partitionCoverNumber_le_iff (z := true)).mp hr
  let U : Matrix X (Fin r) ℝ := Matrix.of fun x i => if x ∈ (C i).1 then 1 else 0
  let V : Matrix (Fin r) Y ℝ := Matrix.of fun i y => if y ∈ (C i).2 then 1 else 0
  have hfact : communicationMatrix ℝ h = U * V := by
    ext x y
    rw [communicationMatrix_apply, Matrix.mul_apply]
    by_cases hxy : h x y = true
    · simp only [hxy, ↓reduceIte]
      have hne : ¬ (h x y = !true) := by rw [hxy]; decide
      obtain ⟨i₀, ⟨hx₀, hy₀⟩, huniq⟩ := hC.2 x trivial y trivial hne
      symm
      rw [Finset.sum_eq_single i₀]
      · simp [U, V, hx₀, hy₀]
      · intro j _ hji
        by_cases hxj : x ∈ (C j).1
        · by_cases hyj : y ∈ (C j).2
          · exact False.elim (hji (huniq j ⟨hxj, hyj⟩))
          · simp [U, V, hyj]
        · simp [U, V, hxj]
      · intro hm; exact absurd (Finset.mem_univ i₀) hm
    · have hf : h x y = false := Bool.eq_false_iff.mpr hxy
      simp only [hxy]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hxi : x ∈ (C i).1
      · by_cases hyi : y ∈ (C i).2
        · have ht : h x y = true := hC.1 i x trivial hxi y trivial hyi
          rw [hf] at ht
          cases ht
        · simp [U, V, hyi]
      · simp [U, V, hxi]
  change (communicationMatrix ℝ h).rank ≤ r
  rw [hfact]
  have hU : U.rank ≤ r := by
    rw [Matrix.rank]
    exact (LinearMap.finrank_range_le U.mulVecLin).trans (by simp)
  exact (Matrix.rank_mul_le_left U V).trans hU

/-- Real rank lower bound `n ≤ rank(liftedPabbarajuZMod n)` via an embedded `n × n` identity
submatrix using the `AND` restriction of `cyclicGadgetZMod`. -/
theorem le_commRank_liftedPabbarajuZMod {n : ℕ} (hn : 2 ≤ n) :
    n ≤ commRank (liftedPabbarajuZMod n hn) := by
  classical
  have hk_le : n / 2 ≤ (Finset.univ : Finset (Fin n)).card := by simp; omega
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq hk_le
  let row (i : Fin n) : ZModDomain n :=
    fun u => if u ∈ pabbarajuPosSet n i S then (7 : ZMod 8) else 0
  let col (j : Fin n) : ZModDomain n :=
    fun u => if u ∈ pabbarajuPosSet n j S then (1 : ZMod 8) else 0
  have hdiag : ∀ i j : Fin n, liftedPabbarajuZMod n hn (row i) (col j) = decide (i = j) := by
    intro i j
    have hg : ∀ u : Fin (n * n),
        cyclicGadgetZMod (row i u) (col j u) =
          (decide (u ∈ pabbarajuPosSet n i S) && decide (u ∈ pabbarajuPosSet n j S)) := fun u => by
      simp only [row, col]
      simpa using cyclicGadgetZMod_and (decide (u ∈ pabbarajuPosSet n i S))
        (decide (u ∈ pabbarajuPosSet n j S))
    by_cases hij : i = j
    · subst hij
      simp only [liftedPabbarajuZMod_apply, hg, Bool.and_self, decide_true]
      exact pabbarajuFun_indicator_eq_true hn i hScard
    · simp only [liftedPabbarajuZMod_apply, hg, decide_eq_false hij]
      have hall0 : (fun u : Fin (n * n) =>
          decide (u ∈ pabbarajuPosSet n i S) && decide (u ∈ pabbarajuPosSet n j S)) =
          fun _ => false := by
        funext u
        by_cases hui : u ∈ pabbarajuPosSet n i S
        · have huj : u ∉ pabbarajuPosSet n j S := by
            intro hmem
            obtain ⟨v₁, _, rfl⟩ := Finset.mem_map.mp hui
            obtain ⟨v₂, _, h2⟩ := Finset.mem_map.mp hmem
            exact hij (Prod.mk.inj (finProdFinEquiv.injective h2)).1.symm
          simp [hui, huj]
        · simp [hui]
      rw [hall0]
      exact pabbarajuFun_zero hn
  let P : Matrix (Fin n) (ZModDomain n) ℝ := Matrix.of fun i x => if x = row i then 1 else 0
  let Q : Matrix (ZModDomain n) (Fin n) ℝ := Matrix.of fun y j => if y = col j then 1 else 0
  have hid : P * communicationMatrix ℝ (liftedPabbarajuZMod n hn) * Q =
      (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    rw [Matrix.mul_apply]
    have hmul : ∀ y : ZModDomain n,
        (P * communicationMatrix ℝ (liftedPabbarajuZMod n hn)) i y =
          communicationMatrix ℝ (liftedPabbarajuZMod n hn) (row i) y := fun y => by
      rw [Matrix.mul_apply, Finset.sum_eq_single (row i)]
      · simp [P]
      · intro x _ hx; simp [P, hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [Finset.sum_congr rfl fun y _ => by rw [hmul y], Finset.sum_eq_single (col j)]
    · simp [Q, communicationMatrix_apply, hdiag i j, Matrix.one_apply]
    · intro y _ hy; simp [Q, hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  calc n = (1 : Matrix (Fin n) (Fin n) ℝ).rank := by simp [Matrix.rank_one]
    _ = (P * communicationMatrix ℝ (liftedPabbarajuZMod n hn) * Q).rank := by rw [hid]
    _ ≤ (P * communicationMatrix ℝ (liftedPabbarajuZMod n hn)).rank :=
        Matrix.rank_mul_le_left _ Q
    _ ≤ commRank (liftedPabbarajuZMod n hn) :=
        Matrix.rank_mul_le_right P _

private theorem commRank_comp_equiv_le {X X' Y Y' : Type*} [Finite X] [Finite X']
    [Fintype Y] [Fintype Y'] (eX : X' ≃ X) (eY : Y' ≃ Y) (h : X → Y → Bool) :
    commRank (fun x' y' => h (eX x') (eY y')) ≤ commRank h := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype X' := Fintype.ofFinite X'
  let P : Matrix X' X ℝ := Matrix.of fun x' x => if x = eX x' then 1 else 0
  let Q : Matrix Y Y' ℝ := Matrix.of fun y y' => if y = eY y' then 1 else 0
  have hprod : communicationMatrix ℝ (fun x' y' => h (eX x') (eY y')) =
      P * communicationMatrix ℝ h * Q := by
    ext x' y'
    rw [Matrix.mul_apply]
    have h1 : ∀ y : Y, (P * communicationMatrix ℝ h) x' y = communicationMatrix ℝ h (eX x') y :=
      fun y => by
        rw [Matrix.mul_apply, Finset.sum_eq_single (eX x')]
        · simp [P]
        · intro x _ hx; simp [P, hx]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [Finset.sum_congr rfl fun y _ => by rw [h1 y], Finset.sum_eq_single (eY y')]
    · simp [Q, communicationMatrix_apply]
    · intro y _ hy; simp [Q, hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  change (communicationMatrix ℝ _).rank ≤ _
  rw [hprod]
  exact (Matrix.rank_mul_le_left _ Q).trans (Matrix.rank_mul_le_right P _)

/-- Equivalence invariance of `commRank` on finite domains. -/
theorem commRank_comp_equiv {X X' Y Y' : Type*} [Finite X] [Finite X'] [Fintype Y] [Fintype Y']
    (eX : X' ≃ X) (eY : Y' ≃ Y) (h : X → Y → Bool) :
    commRank (fun x' y' => h (eX x') (eY y')) = commRank h := by
  refine le_antisymm (commRank_comp_equiv_le eX eY h) ?_
  have hback := commRank_comp_equiv_le eX.symm eY.symm (fun x' y' => h (eX x') (eY y'))
  simpa using hback

/-- **Corollary 4.2 (`corollary:log-rank`, `lifting.tex:32-38`)**: There exists a family of
two-party Boolean functions `h` with arbitrarily large `rank(h)` satisfying
`D(h) ≥ c * (log rank(h))²` for an explicit constant `c > 0`. -/
theorem corollary_log_rank :
    ∃ c : ℝ, 0 < c ∧
      ∀ R : ℕ, ∃ (m : ℕ) (h : BitString m → BitString m → Bool),
        R ≤ commRank h ∧
        detCommComplexity h ≠ ⊤ ∧
        c * (Real.log (commRank h : ℝ)) ^ 2 ≤ ((detCommComplexity h).toNat : ℝ) := by
  have hc_pos : 0 < Real.log (1 / specRho) / 5000 :=
    div_pos (Real.log_pos ((one_lt_div specRho_pos).mpr specRho_lt_one)) (by norm_num)
  refine ⟨(Real.log (1 / specRho) / 5000) / ((44 * Real.log 2) ^ 2 * Real.log 2),
    by positivity, fun R => ?_⟩
  let n : ℕ := max 88 R
  have hn88 : 88 ≤ n := le_max_left _ _
  have hn2 : 2 ≤ n := by omega
  let h := liftedPabbaraju n hn2
  let e := (bitStringThreeEquiv (n * n)).trans (liftDomainEquiv (n * n))
  have hfun : h = fun x y => liftedPabbarajuZMod n hn2 (e x) (e y) := by
    funext x y; exact liftedPabbaraju_eq_zmod hn2 x y
  have hrk_eq : commRank h = commRank (liftedPabbarajuZMod n hn2) := by
    rw [hfun]; exact commRank_comp_equiv e e (liftedPabbarajuZMod n hn2)
  have hdet_ne_top : detCommComplexity h ≠ ⊤ := by
    have htriv : detCommComplexity h ≤ ((3 * (n * n) + 1 : ℕ) : ℕ∞) := by
      simpa using Protocol.ecomplexityFun_le_succ h
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) htriv
  refine ⟨3 * (n * n), h, ?_, hdet_ne_top, ?_⟩
  · rw [hrk_eq]
    exact (le_max_right 88 R).trans (le_commRank_liftedPabbarajuZMod hn2)
  · have hpar := par1_liftedPabbaraju_le hn2
    have hrk_le : commRank h ≤ 2 ^ (44 * n) := commRank_le_par1 h hpar
    have hge1 : 1 ≤ commRank h := by
      rw [hrk_eq]; exact (by omega : 1 ≤ n).trans (le_commRank_liftedPabbarajuZMod hn2)
    have hrk_pos : (0 : ℝ) < (commRank h : ℝ) := by exact_mod_cast hge1
    have hlog_rk : Real.log (commRank h : ℝ) ≤ (44 * Real.log 2) * (n : ℝ) := by
      have h1 : (commRank h : ℝ) ≤ (2 : ℝ) ^ (44 * n) := by exact_mod_cast hrk_le
      have h2 := Real.log_le_log hrk_pos h1
      rw [Real.log_pow] at h2
      push_cast at h2
      linarith
    have hlog_rk_nn : 0 ≤ Real.log (commRank h : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hge1)
    have hlog_sq : (Real.log (commRank h : ℝ)) ^ 2 ≤ (44 * Real.log 2) ^ 2 * (n : ℝ) ^ 2 := by
      calc (Real.log (commRank h : ℝ)) ^ 2
          ≤ ((44 * Real.log 2) * (n : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_rk_nn hlog_rk 2
        _ = (44 * Real.log 2) ^ 2 * (n : ℝ) ^ 2 := by ring
    set D : ℕ := (detCommComplexity h).toNat
    have hco_le : coNondetCommComplexity h ≤ D := by
      have h1 : coNondetCommComplexity h ≤ detCommComplexity h :=
        Nondeterministic.ecomplexityFun_le_protocol false
      rwa [← ENat.natCast_toNat hdet_ne_top] at h1
    have hcov_le : cov0 h ≤ (2 ^ D : ℕ) :=
      (Nondeterministic.ecomplexity_le_iff_coverNumber_le).mp hco_le
    have hcov_zmod : cov0 (liftedPabbarajuZMod n hn2) ≤ (2 ^ D : ℕ) := by
      rw [← cov0_comp_equiv e e (liftedPabbarajuZMod n hn2), ← hfun]
      exact hcov_le
    have hlog_cov := cov0_liftedPabbarajuZMod_ge hn88 hcov_zmod
    have hlog2D : Real.log ((2 ^ D : ℕ) : ℝ) = (D : ℝ) * Real.log 2 := by
      push_cast; rw [Real.log_pow]
    rw [hlog2D] at hlog_cov
    have hden_pos : 0 < (44 * Real.log 2) ^ 2 * Real.log 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    have hstep1 : Real.log (1 / specRho) / 5000 * (Real.log (commRank h : ℝ)) ^ 2 ≤
        Real.log (1 / specRho) / 5000 * ((44 * Real.log 2) ^ 2 * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hlog_sq hc_pos.le
    have hstep2 : Real.log (1 / specRho) / 5000 * ((44 * Real.log 2) ^ 2 * (n : ℝ) ^ 2) =
        (44 * Real.log 2) ^ 2 * (((n : ℝ) ^ 2 / 5000) * Real.log (1 / specRho)) := by ring
    have hstep3 : (44 * Real.log 2) ^ 2 * (((n : ℝ) ^ 2 / 5000) * Real.log (1 / specRho)) ≤
        (44 * Real.log 2) ^ 2 * ((D : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_left hlog_cov (by positivity)
    linarith

end CommunicationCorollaries

end Papers.arxiv_2608_02533
