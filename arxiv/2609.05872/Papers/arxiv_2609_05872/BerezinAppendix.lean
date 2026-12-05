module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuhe Liu, "An Algebraic Proof of
   Gauge-Fixing Independence", arXiv:2609.05872 (v1), https://arxiv.org/abs/2609.05872. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05872.AlgebraicMainTheorem

import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 8 Appendix: Formal Berezin Integral Identities

Formalizes Section 8 ("Appendix: Formal Integral Interpretation of the Lemmas and Proofs",
lines 1795--1890) of Jiuhe Liu, "An Algebraic Proof of Gauge-Fixing Independence"
(`arXiv:2609.05872v1`):

* Formal Berezin top-form functional `berezinIntegral : GhostAlgebra A m →ₗ[A] A` normalized so that
  $\int c^1 \bar{c}_1 \cdots c^m \bar{c}_m \, Dc D\bar{c} = 1$;
* Vanishing of the Berezin integral on total ghost and antighost derivatives
  (`berezinIntegral_ghostContractCBar_eq_zero`, `berezinIntegral_ghostContractC_eq_zero`,
  line 1802);
* Bilinear ghost form `ghostBilForm L = \sum_{a, b} c^a \bar{c}_b L_a^b`, factored exponential
  `ghostBilExp L`, and its identity with the truncated exponential series
  $\sum_{k=0}^m \frac{1}{k!} (c^a \bar{c}_b L_a^b)^k$ over $\mathbb{Q}$-algebras
  (`ghostBilExp_eq_sum_pow_div_factorial`);
* Gaussian Berezin determinant `berezinIntegral_ghostBilExp` ($\int \exp(c^a \bar{c}_b L_a^b) \,
  Dc D\bar{c} = \det L$), two-point correlation identity `berezinIntegral_ghostBilExp_two_point`
  (line 1867), four-point correlation identity `berezinIntegral_ghostBilExp_four_point` (line 1868),
  antisymmetrized Lie-derivative action identity `sum_varC_lieDeriv_iOverHFaddeevPopovAction`
  (lines 1847--1856), and unimodular Lie trace cancellation `berezin_unimodular_lie_vanishing`
  (lines 1873--1878).

## Source correspondence

* `Algebraic_Proof_of_Gauge_Fixing_Independence.tex`:
  Section 8 Appendix, lines 1795--1890 of `arXiv:2609.05872v1`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_05872

open scoped BigOperators Matrix
open FormalBRSTSeries

section BerezinIntegralCore

variable {A : Type*} [CommRing A] {m : ℕ}

/-- Formal Berezin integral $\int (\cdot) \, Dc D\bar{c} : \bigwedge^* A\{c, \bar{c}\} \to A$,
extracting the top exterior-basis coefficient of $c^1 \cdots c^m \bar{c}_1 \cdots \bar{c}_m$ with
Koszul sign $(-1)^{m(m-1)/2}$ so that
$\int c^1 \bar{c}_1 \cdots c^m \bar{c}_m \, Dc D\bar{c} = 1$. -/
noncomputable def berezinIntegral : GhostAlgebra A m →ₗ[A] A where
  toFun u := (-1 : A) ^ (m * (m - 1) / 2) *
    ((ghostGenBasis A m).ExteriorAlgebra.repr u) Finset.univ
  map_add' u v := by simp [mul_add]
  map_smul' r u := by simp [mul_left_comm]

theorem berezinIntegral_def (u : GhostAlgebra A m) :
    berezinIntegral u =
      (-1 : A) ^ (m * (m - 1) / 2) *
        ((ghostGenBasis A m).ExteriorAlgebra.repr u) Finset.univ := by rfl

private theorem list_ofFn_get_map {α β : Type*} (f : α → β) :
    ∀ l : List α, (List.ofFn fun r : Fin l.length ↦ f (l.get r)) = l.map f
  | [] => by simp
  | a :: tl => by
    rw [List.ofFn_succ, List.map_cons]
    congr 1
    exact list_ofFn_get_map f tl

/-- Any product of strictly fewer than $2m$ exterior generators has vanishing `berezinIntegral`. -/
theorem berezinIntegral_prod_iota_eq_zero_of_lt (l : List (Fin (m + m))) (hl : l.length < m + m) :
    berezinIntegral
      ((l.map fun i ↦ ExteriorAlgebra.ι A (ghostGenBasis A m i)).prod : GhostAlgebra A m) = 0 := by
  let k := l.length
  let x : Fin k → Fin (m + m) := l.get
  have hprod_multi :
      ((l.map fun i ↦ ExteriorAlgebra.ι A (ghostGenBasis A m i)).prod : GhostAlgebra A m) =
        ExteriorAlgebra.ιMulti A k (fun r ↦ ghostGenBasis A m (x r)) := by
    rw [ExteriorAlgebra.ιMulti_apply]
    congr 1
    rw [← list_ofFn_get_map (fun i ↦ ExteriorAlgebra.ι A (ghostGenBasis A m i)) l]
  rw [hprod_multi, berezinIntegral_def]
  by_cases hx : Function.Injective x
  · let S : Finset (Fin (m + m)) := Finset.univ.image x
    have hS : S.card = k := by
      dsimp only [S]; rw [Finset.card_image_of_injective _ hx, Finset.card_fin]
    let x₀ : Fin k ↪o Fin (m + m) := S.orderEmbOfFin hS
    let ex : Fin k ≃ S := Equiv.ofBijective
      (fun r ↦ ⟨x r, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)
      ⟨fun r₁ r₂ h ↦ hx (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨r, rfl⟩⟩
    let ex₀ : Fin k ≃ S := (S.orderIsoOfFin hS).toEquiv
    let σ : Equiv.Perm (Fin k) := ex.trans ex₀.symm
    have hσ : ∀ r, x₀ (σ r) = x r := fun r ↦
      congrArg Subtype.val (ex₀.apply_symm_apply (ex r))
    have hcomp : (fun r ↦ ghostGenBasis A m (x r)) =
        (fun r ↦ ghostGenBasis A m (x₀ r)) ∘ σ := by
      ext r; simp [hσ]
    have hbas : ((ghostGenBasis A m).ExteriorAlgebra S : GhostAlgebra A m) =
        ExteriorAlgebra.ιMulti A k (fun r ↦ ghostGenBasis A m (x₀ r)) := by
      rw [ExteriorAlgebra.basis_apply_ofCard (ghostGenBasis A m) hS, ExteriorAlgebra.ιMulti_family]
      rfl
    have hSne : S ≠ Finset.univ := fun heq ↦ by
      rw [heq, Finset.card_univ, Fintype.card_fin] at hS
      omega
    rw [hcomp, AlternatingMap.map_perm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · rw [hs, one_smul, ← hbas, Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hSne),
        mul_zero]
    · rw [hs, Units.neg_smul, one_smul, ← hbas, map_neg, Finsupp.coe_neg, Pi.neg_apply,
        Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hSne), neg_zero, mul_zero]
  · simp only [Function.Injective, not_forall] at hx
    obtain ⟨r₁, r₂, hr_eq, hr_ne⟩ := hx
    have h0 : ExteriorAlgebra.ιMulti A k (fun r ↦ ghostGenBasis A m (x r)) = 0 := by
      refine ExteriorAlgebra.ιMulti_eq_zero_of_not_inj fun h ↦ hr_ne (h ?_)
      dsimp only
      rw [hr_eq]
    rw [h0, map_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]

private theorem iota_ghostGenBasis_mem_parity_one (i : Fin (m + m)) :
    (ExteriorAlgebra.ι A (ghostGenBasis A m i) : GhostAlgebra A m) ∈ ghostParity 1 := by
  by_cases hi : i.1 < m
  · let a' : Fin m := ⟨i.1, hi⟩
    have hie : i = Fin.castAdd m a' := rfl
    rw [hie, ← ghostC_eq_iota_basis]
    exact ghostC_mem_parity_one a'
  · let b' : Fin m := ⟨i.1 - m, by omega⟩
    have hie : i = Fin.natAdd m b' := by ext; dsimp [b']; omega
    rw [hie, ← ghostCBar_eq_iota_basis]
    exact ghostCBar_mem_parity_one b'

private theorem berezinIntegral_mul_oddDeriv_prod_iota
    (D : GhostAlgebra A m →ₗ[A] GhostAlgebra A m)
    (hD1 : D 1 = 0)
    (hDi : ∀ i : Fin (m + m),
      ∃ c : A, D (ExteriorAlgebra.ι A (ghostGenBasis A m i)) = c • 1)
    (hDmul : ∀ u v : GhostAlgebra A m, D (u * v) = D u * v + ghostInvolute u * D v) :
    ∀ (tl pre : List (Fin (m + m))), pre.length + tl.length ≤ m + m →
      berezinIntegral
        (((pre.map fun i ↦ ExteriorAlgebra.ι A (ghostGenBasis A m i)).prod : GhostAlgebra A m) *
          D ((tl.map fun i ↦ ExteriorAlgebra.ι A (ghostGenBasis A m i)).prod)) = 0
  | [], pre, _ => by
    simp [hD1]
  | i :: tl', pre, hlen => by
    simp only [List.map_cons, List.prod_cons]
    obtain ⟨c, hc⟩ := hDi i
    have hinv : ghostInvolute
        (ExteriorAlgebra.ι A (ghostGenBasis A m i) : GhostAlgebra A m) =
        -ExteriorAlgebra.ι A (ghostGenBasis A m i) :=
      ghostInvolute_eq_neg_of_mem_parity_one (iota_ghostGenBasis_mem_parity_one i)
    have hstep :
        D (ExteriorAlgebra.ι A (ghostGenBasis A m i) *
          (tl'.map fun j ↦ ExteriorAlgebra.ι A (ghostGenBasis A m j)).prod) =
        c • (tl'.map fun j ↦ ExteriorAlgebra.ι A (ghostGenBasis A m j)).prod -
          ExteriorAlgebra.ι A (ghostGenBasis A m i) *
            D ((tl'.map fun j ↦ ExteriorAlgebra.ι A (ghostGenBasis A m j)).prod) := by
      rw [hDmul, hc, hinv, smul_mul_assoc, one_mul, neg_mul, sub_eq_add_neg]
    rw [hstep, mul_sub, mul_smul_comm, map_sub, map_smul]
    have h1 :
        ((pre.map fun j ↦ ExteriorAlgebra.ι A (ghostGenBasis A m j)).prod : GhostAlgebra A m) *
          (tl'.map fun j ↦ ExteriorAlgebra.ι A (ghostGenBasis A m j)).prod =
        ((pre ++ tl').map fun j ↦ ExteriorAlgebra.ι A (ghostGenBasis A m j)).prod := by
      rw [List.map_append, List.prod_append]
    have h2 :
        ((pre.map fun j ↦ ExteriorAlgebra.ι A (ghostGenBasis A m j)).prod : GhostAlgebra A m) *
          (ExteriorAlgebra.ι A (ghostGenBasis A m i) *
            D ((tl'.map fun j ↦ ExteriorAlgebra.ι A (ghostGenBasis A m j)).prod)) =
        (((pre ++ [i]).map fun j ↦ ExteriorAlgebra.ι A (ghostGenBasis A m j)).prod) *
          D ((tl'.map fun j ↦ ExteriorAlgebra.ι A (ghostGenBasis A m j)).prod) := by
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, mul_assoc]
    have hlt1 : (pre ++ tl').length < m + m := by
      simp only [List.length_cons] at hlen
      rw [List.length_append]
      omega
    have hle2 : (pre ++ [i]).length + tl'.length ≤ m + m := by
      simp only [List.length_cons] at hlen
      rw [List.length_append, List.length_singleton]
      omega
    rw [h1, h2, berezinIntegral_prod_iota_eq_zero_of_lt _ hlt1,
      berezinIntegral_mul_oddDeriv_prod_iota D hD1 hDi hDmul tl' (pre ++ [i]) hle2,
      smul_zero, sub_zero]

/-- **Section 8 total antighost-derivative vanishing** (line 1802):
The Berezin integral of $\iota_{\partial / \partial \bar{c}_a} u$ (hence also of the right
derivative $u \overleftarrow{\partial} / \partial \bar{c}_a$) vanishes for every $a$ and $u$. -/
theorem berezinIntegral_ghostContractCBar_eq_zero (a : Fin m) (u : GhostAlgebra A m) :
    berezinIntegral (ghostContractCBar a u) = 0 := by
  classical
  let b := (ghostGenBasis A m).ExteriorAlgebra
  rw [← b.sum_repr u, map_sum, map_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [LinearMap.map_smul, LinearMap.map_smul]
  have hs_eq : (b s : GhostAlgebra A m) =
      ((s.sort (· ≤ ·)).map fun i ↦ ExteriorAlgebra.ι A (ghostGenBasis A m i)).prod := by
    dsimp only [b]
    rw [(ghostGenBasis A m).exteriorAlgebra_eq_prod_map_sort, List.map_map]
    rfl
  have hslen : (s.sort (· ≤ ·)).length ≤ m + m := by
    rw [Finset.length_sort]
    exact le_trans (Finset.card_le_univ s) (by simp)
  have hDi : ∀ i : Fin (m + m),
      ∃ c : A,
        ghostContractCBar a (ExteriorAlgebra.ι A (ghostGenBasis A m i)) = c • 1 := fun i ↦ by
    by_cases hi : i.1 < m
    · let a' : Fin m := ⟨i.1, hi⟩
      have hie : i = Fin.castAdd m a' := rfl
      refine ⟨0, ?_⟩
      rw [hie, ← ghostC_eq_iota_basis, ghostContractCBar_ghostC, zero_smul]
    · let b' : Fin m := ⟨i.1 - m, by omega⟩
      have hie : i = Fin.natAdd m b' := by ext; dsimp [b']; omega
      refine ⟨if b' = a then 1 else 0, ?_⟩
      rw [hie, ← ghostCBar_eq_iota_basis, ghostContractCBar_ghostCBar]
      split_ifs <;> simp
  have h0 := berezinIntegral_mul_oddDeriv_prod_iota (ghostContractCBar a)
    (ghostContractCBar_one a) hDi (ghostContractCBar_mul a)
    (s.sort (· ≤ ·)) [] (by simpa using hslen)
  simp only [List.map_nil, List.prod_nil, one_mul] at h0
  rw [hs_eq, h0, smul_zero]

/-- **Section 8 total ghost-derivative vanishing**:
The Berezin integral of $\iota_{\partial / \partial c^a} u$ vanishes for every $a$ and $u$. -/
theorem berezinIntegral_ghostContractC_eq_zero (a : Fin m) (u : GhostAlgebra A m) :
    berezinIntegral (ghostContractC a u) = 0 := by
  classical
  let b := (ghostGenBasis A m).ExteriorAlgebra
  rw [← b.sum_repr u, map_sum, map_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [LinearMap.map_smul, LinearMap.map_smul]
  have hs_eq : (b s : GhostAlgebra A m) =
      ((s.sort (· ≤ ·)).map fun i ↦ ExteriorAlgebra.ι A (ghostGenBasis A m i)).prod := by
    dsimp only [b]
    rw [(ghostGenBasis A m).exteriorAlgebra_eq_prod_map_sort, List.map_map]
    rfl
  have hslen : (s.sort (· ≤ ·)).length ≤ m + m := by
    rw [Finset.length_sort]
    exact le_trans (Finset.card_le_univ s) (by simp)
  have hDi : ∀ i : Fin (m + m),
      ∃ c : A,
        ghostContractC a (ExteriorAlgebra.ι A (ghostGenBasis A m i)) = c • 1 := fun i ↦ by
    by_cases hi : i.1 < m
    · let a' : Fin m := ⟨i.1, hi⟩
      have hie : i = Fin.castAdd m a' := rfl
      refine ⟨if a' = a then 1 else 0, ?_⟩
      rw [hie, ← ghostC_eq_iota_basis, ghostContractC_ghostC]
      split_ifs <;> simp
    · let b' : Fin m := ⟨i.1 - m, by omega⟩
      have hie : i = Fin.natAdd m b' := by ext; dsimp [b']; omega
      refine ⟨0, ?_⟩
      rw [hie, ← ghostCBar_eq_iota_basis, ghostContractC_ghostCBar, zero_smul]
  have h0 := berezinIntegral_mul_oddDeriv_prod_iota (ghostContractC a)
    (ghostContractC_one a) hDi (ghostContractC_mul a)
    (s.sort (· ≤ ·)) [] (by simpa using hslen)
  simp only [List.map_nil, List.prod_nil, one_mul] at h0
  rw [hs_eq, h0, smul_zero]

private theorem add_choose_two_eq : ∀ k : ℕ, k + k * (k - 1) / 2 = (k + 1) * k / 2
  | 0 => rfl
  | k + 1 => by
    obtain ⟨q, hq⟩ := Nat.even_mul_pred_self (k + 1)
    have h1 : (k + 1) * k = 2 * q := by simpa [two_mul] using hq
    have h2 : (k + 2) * (k + 1) = 2 * (q + (k + 1)) := by
      calc (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
        _ = 2 * (q + (k + 1)) := by rw [h1]; ring
    simp only [Nat.add_sub_cancel, h1, h2, Nat.mul_div_right _ (by decide : 0 < 2)]
    omega

private theorem prod_ofFn_ghostC_ghostCBar :
    ∀ {k : ℕ} (f g : Fin k → Fin m),
      (List.ofFn fun i : Fin k ↦ (ghostC (f i) * ghostCBar (g i) : GhostAlgebra A m)).prod =
        (-1 : A) ^ (k * (k - 1) / 2) • (ghostCProd f * ghostCBarProd g)
  | 0, _, _ => by simp [ghostCProd_zero, ghostCBarProd_zero]
  | k + 1, f, g => by
    have ih := prod_ofFn_ghostC_ghostCBar (f ∘ Fin.succ) (g ∘ Fin.succ)
    dsimp only [Function.comp_apply] at ih
    rw [List.ofFn_succ, List.prod_cons, ih, mul_smul_comm]
    have hmove :
        (ghostC (f 0) * ghostCBar (g 0) : GhostAlgebra A m) *
          (ghostCProd (f ∘ Fin.succ) * ghostCBarProd (g ∘ Fin.succ)) =
        (-1 : A) ^ k • (ghostCProd f * ghostCBarProd g) := by
      calc (ghostC (f 0) * ghostCBar (g 0) : GhostAlgebra A m) *
            (ghostCProd (f ∘ Fin.succ) * ghostCBarProd (g ∘ Fin.succ))
          = ghostC (f 0) * ((ghostCBar (g 0) * ghostCProd (f ∘ Fin.succ)) *
              ghostCBarProd (g ∘ Fin.succ)) := by simp only [mul_assoc]
        _ = (-1 : A) ^ k • (ghostCProd f * ghostCBarProd g) := by
            have hassoc4 : ∀ x y z w : GhostAlgebra A m,
                x * (y * z * w) = (x * y) * (z * w) :=
              fun _ _ _ _ ↦ by simp only [mul_assoc]
            rw [ghostCBar_mul_ghostCProd, smul_mul_assoc, mul_smul_comm, hassoc4,
              ← ghostCProd_succ, ← ghostCBarProd_succ]
    rw [hmove, smul_smul, ← pow_add, add_comm (k * (k - 1) / 2) k, add_choose_two_eq,
      Nat.add_sub_cancel]

private theorem top_basis_eq_ghostCProd_mul_ghostCBarProd :
    ((ghostGenBasis A m).ExteriorAlgebra Finset.univ : GhostAlgebra A m) =
      ghostCProd id * ghostCBarProd id := by
  let f : Fin (m + m) → Fin (m + m) := Fin.append (Fin.castAdd m) (Fin.natAdd m)
  have hf_id : ∀ x : Fin (m + m), f x = x := fun x ↦ by
    by_cases hx : x.1 < m
    · let i : Fin m := ⟨x.1, hx⟩
      have hxe : x = Fin.castAdd m i := rfl
      dsimp only [f]
      rw [hxe, Fin.append_left]
    · let j : Fin m := ⟨x.1 - m, by omega⟩
      have hxe : x = Fin.natAdd m j := by ext; dsimp [j]; omega
      dsimp only [f]
      rw [hxe, Fin.append_right]
  have hcard : (Finset.univ : Finset (Fin (m + m))).card = m + m := by simp
  have hf_emb : f = ⇑(Finset.univ.orderEmbOfFin hcard) := by
    refine Finset.orderEmbOfFin_unique hcard (fun _ ↦ Finset.mem_univ _) (fun x y hxy ↦ ?_)
    simpa [hf_id] using hxy
  have hc_multi : (ghostCProd (id : Fin m → Fin m) : GhostAlgebra A m) =
      ExteriorAlgebra.ιMulti A m (fun i ↦ ghostGenBasis A m (Fin.castAdd m i)) := by
    rw [ghostCProd_def, ExteriorAlgebra.ιMulti_apply]
    congr 2; ext i; exact ghostC_eq_iota_basis i
  have hcb_multi : (ghostCBarProd (id : Fin m → Fin m) : GhostAlgebra A m) =
      ExteriorAlgebra.ιMulti A m (fun j ↦ ghostGenBasis A m (Fin.natAdd m j)) := by
    rw [ghostCBarProd_def, ExteriorAlgebra.ιMulti_apply]
    congr 2; ext j; exact ghostCBar_eq_iota_basis j
  rw [hc_multi, hcb_multi, ExteriorAlgebra.ιMulti_mul_ιMulti,
    ExteriorAlgebra.basis_apply_ofCard (ghostGenBasis A m) hcard,
    ExteriorAlgebra.ιMulti_family]
  congr 1
  funext x
  simp only [Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply,
    Set.powersetCard.ofCard, ← hf_emb]
  by_cases hx : x.1 < m
  · let i : Fin m := ⟨x.1, hx⟩
    have hxe : x = Fin.castAdd m i := rfl
    dsimp only [f]
    rw [hxe, Fin.append_left, Fin.append_left]
  · let j : Fin m := ⟨x.1 - m, by omega⟩
    have hxe : x = Fin.natAdd m j := by ext; dsimp [j]; omega
    dsimp only [f]
    rw [hxe, Fin.append_right, Fin.append_right]

/-- Evaluation of `berezinIntegral` on $c^1 \bar{c}_{\sigma(1)} \cdots c^m \bar{c}_{\sigma(m)}$:
vanishes if $\sigma$ is not injective, and equals $\mathrm{sgn}(\sigma)$ when $\sigma$ is a
permutation. -/
theorem berezinIntegral_prod_ghostC_mul_ghostCBar (σ : Fin m → Fin m) :
    berezinIntegral
        ((List.ofFn fun a : Fin m ↦ (ghostC a * ghostCBar (σ a) : GhostAlgebra A m)).prod) =
      if h : Function.Injective σ then
        Equiv.Perm.sign (Equiv.ofBijective σ (Finite.injective_iff_bijective.mp h)) • (1 : A)
      else 0 := by
  have hp := prod_ofFn_ghostC_ghostCBar (A := A) id σ
  dsimp only [id_eq] at hp
  rw [hp, LinearMap.map_smul]
  have hcb_multi : ∀ g : Fin m → Fin m,
      (ghostCBarProd g : GhostAlgebra A m) =
        ExteriorAlgebra.ιMulti A m (fun j ↦ ghostGenBasis A m (Fin.natAdd m (g j))) := fun g ↦ by
    rw [ghostCBarProd_def, ExteriorAlgebra.ιMulti_apply]
    congr 2; ext j; exact ghostCBar_eq_iota_basis (g j)
  by_cases h : Function.Injective σ
  · simp only [h, ↓reduceDIte]
    let π : Equiv.Perm (Fin m) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp h)
    change _ = Equiv.Perm.sign π • (1 : A)
    have hπ : ∀ j, π j = σ j := fun _ ↦ rfl
    have hperm : (ghostCBarProd σ : GhostAlgebra A m) =
        Equiv.Perm.sign π • ghostCBarProd id := by
      rw [hcb_multi σ, hcb_multi id]
      have hcomp : (fun j ↦ ghostGenBasis A m (Fin.natAdd m (σ j))) =
          (fun j ↦ ghostGenBasis A m (Fin.natAdd m j)) ∘ π := by
        ext j; simp [hπ]
      rw [hcomp, AlternatingMap.map_perm]
      rfl
    have hsq : (-1 : A) ^ (m * (m - 1) / 2) * (-1 : A) ^ (m * (m - 1) / 2) = 1 := by
      rw [← mul_pow]; norm_num
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · simp only [hperm, hs, one_smul, ← top_basis_eq_ghostCProd_mul_ghostCBarProd,
        berezinIntegral_def, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one, smul_eq_mul]
      exact hsq
    · simp only [hperm, hs, Units.neg_smul, one_smul, mul_neg, map_neg,
        ← top_basis_eq_ghostCProd_mul_ghostCBarProd, berezinIntegral_def, Module.Basis.repr_self,
        Finsupp.single_eq_same, mul_one, smul_eq_mul]
      rw [hsq]
  · simp only [h, ↓reduceDIte]
    simp only [Function.Injective, not_forall] at h
    obtain ⟨j₁, j₂, hj_eq, hj_ne⟩ := h
    have h0 : (ghostCBarProd σ : GhostAlgebra A m) = 0 := by
      rw [hcb_multi σ]
      refine ExteriorAlgebra.ιMulti_eq_zero_of_not_inj fun hinj ↦ hj_ne (hinj ?_)
      dsimp only; rw [hj_eq]
    rw [h0, mul_zero, map_zero, smul_zero]

private theorem list_prod_map_sum {α β R : Type*} [Semiring R] [Fintype β] (F : α → β → R) :
    ∀ s : List α,
      (s.map fun a ↦ ∑ b : β, F a b).prod =
        ∑ f : Fin s.length → β, (List.ofFn fun r : Fin s.length ↦ F (s.get r) (f r)).prod
  | [] => by simp
  | a :: tl => by
    simp only [List.map_cons, List.prod_cons, list_prod_map_sum F tl, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    let e : β × (Fin tl.length → β) ≃ (Fin (tl.length + 1) → β) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, f ∘ Fin.succ)
        left_inv := fun ⟨b, g⟩ ↦ by ext <;> simp
        right_inv := fun f ↦ by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp }
    let G : β × (Fin tl.length → β) → R :=
      fun p ↦ F a p.1 * (List.ofFn fun r ↦ F (tl.get r) (p.2 r)).prod
    change (∑ y : β, ∑ x : Fin tl.length → β, G (y, x)) = _
    rw [← Fintype.sum_prod_type G]
    refine Fintype.sum_equiv e _ _ fun p ↦ ?_
    rcases p with ⟨b, g⟩
    simp [G, e, List.ofFn_succ]

private theorem list_prod_ofFn_smul {k : ℕ} {M : Type*} [Ring M] [Algebra A M]
    (c : Fin k → A) (v : Fin k → M) :
    (List.ofFn fun r : Fin k ↦ c r • v r).prod =
      (∏ r : Fin k, c r) • (List.ofFn v).prod := by
  induction k with
  | zero => simp
  | succ k' ih =>
    have ih' := ih (c ∘ Fin.succ) (v ∘ Fin.succ)
    dsimp only [Function.comp_def] at ih'
    rw [List.ofFn_succ, List.prod_cons, ih', Fin.prod_univ_succ,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    simp [List.ofFn_succ]

private theorem berezinIntegral_list_prod_quad_eq_zero_of_lt (s : List (Fin m))
    (hs : s.length < m) (M : Fin m → Fin m → A) :
    berezinIntegral
      ((s.map fun a ↦ ∑ b : Fin m, M a b • (ghostC a * ghostCBar b : GhostAlgebra A m)).prod) =
        0 := by
  rw [list_prod_map_sum, map_sum]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  rw [list_prod_ofFn_smul, LinearMap.map_smul]
  let pairs : List (Fin m × Fin m) := List.ofFn fun r : Fin s.length ↦ (s.get r, f r)
  let l2 : List (Fin (m + m)) :=
    pairs.flatMap fun p ↦ [Fin.castAdd m p.1, Fin.natAdd m p.2]
  have hprod_eq :
      (List.ofFn fun r : Fin s.length ↦
        (ghostC (s.get r) * ghostCBar (f r) : GhostAlgebra A m)).prod =
      (l2.map fun i ↦ ExteriorAlgebra.ι A (ghostGenBasis A m i)).prod := by
    have hmap :
        (List.ofFn fun r : Fin s.length ↦
          (ghostC (s.get r) * ghostCBar (f r) : GhostAlgebra A m)) =
        pairs.map fun p ↦ (ghostC p.1 * ghostCBar p.2 : GhostAlgebra A m) := by
      dsimp only [pairs]
      rw [List.map_ofFn]
      rfl
    rw [hmap]
    dsimp only [l2]
    generalize pairs = ps
    induction ps with
    | nil => simp
    | cons p tl ih =>
      rw [List.map_cons, List.prod_cons, ih, List.flatMap_cons, List.map_append, List.prod_append]
      simp [ghostC_eq_iota_basis, ghostCBar_eq_iota_basis, mul_assoc]
  have hl2_len : l2.length < m + m := by
    have hflat_len : ∀ ps : List (Fin m × Fin m),
        (ps.flatMap fun p ↦ [Fin.castAdd m p.1, Fin.natAdd m p.2]).length = 2 * ps.length := by
      intro ps
      induction ps with
      | nil => simp
      | cons _ tl ih =>
        rw [List.flatMap_cons, List.length_append, ih]
        simp; omega
    dsimp only [l2, pairs]
    rw [hflat_len, List.length_ofFn]
    omega
  rw [hprod_eq, berezinIntegral_prod_iota_eq_zero_of_lt l2 hl2_len, smul_zero]

private theorem list_prod_one_add_decomp {α R : Type*} [Semiring R] (η : α → R) :
    ∀ l : List α,
      ∃ short : List (List α),
        (∀ s ∈ short, s.length < l.length) ∧
          (l.map fun a ↦ 1 + η a).prod =
            (l.map η).prod + (short.map fun s ↦ (s.map η).prod).sum
  | [] => ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), by simp⟩
  | a :: tl => by
    obtain ⟨short, hshort_len, ih⟩ := list_prod_one_add_decomp η tl
    refine ⟨tl :: (short ++ short.map (a :: ·)), ?_, ?_⟩
    · intro s hs
      simp only [List.mem_cons, List.mem_append, List.mem_map] at hs
      rcases hs with rfl | hs_mem | ⟨s', hs'_mem, rfl⟩
      · simp
      · have := hshort_len s hs_mem; simp; omega
      · have := hshort_len s' hs'_mem; simp; omega
    · have hmap_cons :
          (short.map (a :: ·)).map (fun s ↦ (s.map η).prod) =
            short.map (fun s ↦ η a * (s.map η).prod) := by
        rw [List.map_map]; rfl
      have hmul_sum : ∀ xs : List (List α),
          η a * (xs.map fun s ↦ (s.map η).prod).sum =
            (xs.map (fun s ↦ η a * (s.map η).prod)).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons _ rest ihr => simp [mul_add, ihr]
      simp only [List.map_cons, List.prod_cons, ih, add_mul, one_mul, mul_add, List.sum_cons,
        List.map_append, List.sum_append, hmap_cons, hmul_sum]
      ac_rfl

end BerezinIntegralCore

section BerezinGaussianIdentities

variable {A : Type*} [CommRing A] {m : ℕ}

/-- Bilinear ghost form $\sum_{a, b = 1}^m c^a \bar{c}_b L_a^b \in \bigwedge^* A\{c, \bar{c}\}$. -/
def ghostBilForm (L : Matrix (Fin m) (Fin m) A) : GhostAlgebra A m :=
  ∑ a : Fin m, ∑ b : Fin m, L a b • (ghostC a * ghostCBar b)

/-- Factored Berezin Gaussian $\exp(c^a \bar{c}_b L_a^b) := \prod_{a=1}^m (1 + \sum_{b=1}^m c^a
\bar{c}_b L_a^b) \in \bigwedge^* A\{c, \bar{c}\}$. -/
def ghostBilExp (L : Matrix (Fin m) (Fin m) A) : GhostAlgebra A m :=
  ((List.finRange m).map fun a ↦
    (1 : GhostAlgebra A m) + ∑ b : Fin m, L a b • (ghostC a * ghostCBar b)).prod

private theorem ghostCBar_mul_ghostC (a d : Fin m) :
    (ghostCBar d * ghostC a : GhostAlgebra A m) = -(ghostC a * ghostCBar d) := by
  have h := (ghostC_ghostCBar_anticomm a d (A := A)).symm
  rwa [neg_eq_iff_eq_neg] at h

private theorem row_ghostBil_mem_parity_zero (L : Matrix (Fin m) (Fin m) A) (a : Fin m) :
    (∑ b : Fin m, L a b • (ghostC a * ghostCBar b : GhostAlgebra A m)) ∈ ghostParity 0 :=
  Submodule.sum_mem _ fun b _ ↦
    Submodule.smul_mem _ _ (ghostC_mul_ghostCBar_mem_parity_zero a b)

private theorem one_add_row_ghostBil_mem_parity_zero (L : Matrix (Fin m) (Fin m) A) (a : Fin m) :
    ((1 : GhostAlgebra A m) + ∑ b : Fin m, L a b • (ghostC a * ghostCBar b)) ∈ ghostParity 0 :=
  Submodule.add_mem _ (SetLike.one_mem_graded _) (row_ghostBil_mem_parity_zero L a)

private theorem row_ghostBil_mul_ghostC_eq_zero (L : Matrix (Fin m) (Fin m) A) (a b : Fin m) :
    (∑ d : Fin m, L a d • (ghostC a * ghostCBar d : GhostAlgebra A m)) *
      (ghostC a * ghostCBar b) = 0 := by
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  rw [smul_mul_assoc]
  have h0 : (ghostC a * ghostCBar d : GhostAlgebra A m) * (ghostC a * ghostCBar b) = 0 := by
    calc (ghostC a * ghostCBar d : GhostAlgebra A m) * (ghostC a * ghostCBar b)
        = ghostC a * (ghostCBar d * ghostC a) * ghostCBar b := by simp only [mul_assoc]
      _ = -(ghostC a * ghostC a * ghostCBar d * ghostCBar b) := by
          rw [ghostCBar_mul_ghostC a d]; simp only [neg_mul, mul_neg, mul_assoc]
      _ = 0 := by simp
  rw [h0, smul_zero]

private theorem row_ghostBil_sq_eq_zero (L : Matrix (Fin m) (Fin m) A) (a : Fin m) :
    (∑ b : Fin m, L a b • (ghostC a * ghostCBar b : GhostAlgebra A m)) *
      (∑ b : Fin m, L a b • (ghostC a * ghostCBar b)) = 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [mul_smul_comm, row_ghostBil_mul_ghostC_eq_zero, smul_zero]

private theorem list_sum_row_ghostBil_pow_gt_eq_zero (L : Matrix (Fin m) (Fin m) A) :
    ∀ (l : List (Fin m)) (k : ℕ), l.length < k →
      ((l.map fun a ↦ ∑ b : Fin m, L a b • (ghostC a * ghostCBar b : GhostAlgebra A m)).sum) ^ k =
        0
  | [], k, hk => by
    simp only [List.length_nil] at hk
    simp [zero_pow (Nat.ne_of_gt hk)]
  | x :: tl, k, hk => by
    let η : Fin m → GhostAlgebra A m :=
      fun a ↦ ∑ b : Fin m, L a b • (ghostC a * ghostCBar b)
    change (η x + (tl.map η).sum) ^ k = 0
    simp only [List.length_cons] at hk
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
    have hcU : Commute (η x) (tl.map η).sum :=
      commute_of_mem_ghostParity_zero_left (row_ghostBil_mem_parity_zero L x) _
    rw [hcU.add_pow]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases j with _ | _ | j'
    · simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      exact list_sum_row_ghostBil_pow_gt_eq_zero L tl (r + 1) (by omega)
    · simp only [zero_add, pow_one, Nat.add_sub_cancel]
      have h0 : (tl.map η).sum ^ r = 0 :=
        list_sum_row_ghostBil_pow_gt_eq_zero L tl r (by omega)
      rw [h0, mul_zero, zero_mul]
    · rw [pow_succ' _ (j' + 1), pow_succ', ← mul_assoc, row_ghostBil_sq_eq_zero L x,
        zero_mul, zero_mul, zero_mul]

/-- Over any commutative $\mathbb{Q}$-algebra $A$, `ghostBilExp L` equals the truncated exponential
power series $\sum_{k=0}^m \frac{1}{k!} (\sum_{a, b} c^a \bar{c}_b L_a^b)^k$. -/
theorem ghostBilExp_eq_sum_pow_div_factorial [Algebra ℚ A] (L : Matrix (Fin m) (Fin m) A) :
    ghostBilExp L =
      ∑ k ∈ Finset.range (m + 1),
        algebraMap ℚ A ((k.factorial : ℚ)⁻¹) • (ghostBilForm L) ^ k := by
  let η : Fin m → GhostAlgebra A m :=
    fun a ↦ ∑ b : Fin m, L a b • (ghostC a * ghostCBar b)
  have hsq : ∀ x : Fin m, η x * η x = 0 := row_ghostBil_sq_eq_zero L
  have hsub : ∀ l : List (Fin m),
      (l.map fun a ↦ 1 + η a).prod =
        ∑ k ∈ Finset.range (l.length + 1),
          algebraMap ℚ A ((k.factorial : ℚ)⁻¹) • (l.map η).sum ^ k := by
    intro l
    induction l with
    | nil => simp
    | cons x tl ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons, ih]
      let U := (tl.map η).sum
      change (1 + η x) * (∑ k ∈ Finset.range (tl.length + 1),
          algebraMap ℚ A ((k.factorial : ℚ)⁻¹) • U ^ k) =
        ∑ k ∈ Finset.range (tl.length + 1 + 1),
          algebraMap ℚ A ((k.factorial : ℚ)⁻¹) • (η x + U) ^ k
      have hcU : Commute (η x) U :=
        commute_of_mem_ghostParity_zero_left (row_ghostBil_mem_parity_zero L x) U
      rw [Finset.sum_range_succ' _ (tl.length + 1)]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, pow_zero, one_smul]
      have hterm : ∀ r : ℕ,
          algebraMap ℚ A (((r + 1).factorial : ℚ)⁻¹) • (η x + U) ^ (r + 1) =
            algebraMap ℚ A (((r + 1).factorial : ℚ)⁻¹) • U ^ (r + 1) +
              algebraMap ℚ A ((r.factorial : ℚ)⁻¹) • (η x * U ^ r) := fun r ↦ by
        rw [hcU.add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
        have htail : (∑ i ∈ Finset.range r,
            η x ^ (i + 1 + 1) * U ^ (r + 1 - (i + 1 + 1)) *
              ((r + 1).choose (i + 1 + 1) : GhostAlgebra A m)) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [pow_succ' _ (i + 1), pow_succ', ← mul_assoc, hsq x, zero_mul, zero_mul, zero_mul]
        rw [htail, zero_add]
        simp only [zero_add, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
          mul_one, pow_one, Nat.add_sub_cancel, Nat.choose_one_right, smul_add]
        rw [add_comm]
        congr 1
        have hnat_mul :
            (η x * U ^ r) * (((r + 1 : ℕ) : GhostAlgebra A m)) =
              ((r + 1 : ℕ) : A) • (η x * U ^ r) := by
          rw [← map_natCast (algebraMap A (GhostAlgebra A m)) (r + 1),
            ← Algebra.commutes, ← Algebra.smul_def]
        rw [hnat_mul, smul_smul, ← map_natCast (algebraMap ℚ A), ← map_mul]
        congr 2
        have hfac : ((r + 1).factorial : ℚ) = ((r + 1 : ℕ) : ℚ) * (r.factorial : ℚ) := by
          exact_mod_cast Nat.factorial_succ r
        have hne1 : ((r + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
        have hne2 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        field_simp [hne1, hne2]
        exact hfac.symm
      rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_add_distrib, add_mul, one_mul,
        Finset.mul_sum]
      have hsmul_η : (∑ k ∈ Finset.range (tl.length + 1),
          η x * (algebraMap ℚ A ((k.factorial : ℚ)⁻¹) • U ^ k)) =
          ∑ k ∈ Finset.range (tl.length + 1),
            algebraMap ℚ A ((k.factorial : ℚ)⁻¹) • (η x * U ^ k) :=
        Finset.sum_congr rfl fun k _ ↦ mul_smul_comm _ _ _
      rw [hsmul_η]
      have hU_split :
          (∑ k ∈ Finset.range (tl.length + 1),
            algebraMap ℚ A ((k.factorial : ℚ)⁻¹) • U ^ k) =
          (∑ r ∈ Finset.range (tl.length + 1),
            algebraMap ℚ A (((r + 1).factorial : ℚ)⁻¹) • U ^ (r + 1)) + 1 := by
        rw [Finset.sum_range_succ' _ tl.length, Finset.sum_range_succ _ tl.length]
        have htop0 : U ^ (tl.length + 1) = 0 :=
          list_sum_row_ghostBil_pow_gt_eq_zero L tl (tl.length + 1) (Nat.lt_succ_self _)
        simp [htop0]
      rw [hU_split]
      abel
  have hfin := hsub (List.finRange m)
  have hsum_eq : ((List.finRange m).map η).sum = ghostBilForm L := by
    rw [← Fin.sum_univ_def]
    rfl
  simpa [ghostBilExp, hsum_eq] using hfin

/-- **Gaussian Berezin determinant**:
$\int \exp(c^a \bar{c}_b L_a^b) \, Dc D\bar{c} = \det L$ over an arbitrary commutative ring $A$. -/
theorem berezinIntegral_ghostBilExp (L : Matrix (Fin m) (Fin m) A) :
    berezinIntegral (ghostBilExp L) = L.det := by
  classical
  let η : Fin m → GhostAlgebra A m :=
    fun a ↦ ∑ b : Fin m, L a b • (ghostC a * ghostCBar b)
  obtain ⟨short, hshort_len, hdecomp⟩ := list_prod_one_add_decomp η (List.finRange m)
  unfold ghostBilExp
  change berezinIntegral (((List.finRange m).map fun a ↦ 1 + η a).prod) = L.det
  rw [hdecomp, map_add]
  have hshort_zero : berezinIntegral ((short.map fun s ↦ (s.map η).prod).sum) = 0 := by
    have hmap_zero : ∀ xs : List (List (Fin m)),
        (∀ s ∈ xs, s.length < m) →
        berezinIntegral ((xs.map fun s ↦ (s.map η).prod).sum) = 0 := by
      intro xs
      induction xs with
      | nil => simp
      | cons s rest ihr =>
        intro hlen
        simp only [List.map_cons, List.sum_cons, map_add]
        have hs0 := berezinIntegral_list_prod_quad_eq_zero_of_lt s
          (hlen s (List.mem_cons_self ..)) L
        have hrest0 := ihr fun t ht ↦ hlen t (List.mem_cons_of_mem _ ht)
        dsimp only [η] at hs0 ⊢
        rw [hs0, hrest0, add_zero]
    exact hmap_zero short fun s hs ↦ by simpa using hshort_len s hs
  rw [hshort_zero, add_zero]
  have htop_sum :
      ((List.finRange m).map η).prod =
        ∑ f : Fin m → Fin m,
          (List.ofFn fun a : Fin m ↦
            L a (f a) • (ghostC a * ghostCBar (f a) : GhostAlgebra A m)).prod := by
    have h1 := list_prod_map_sum
      (fun (a b : Fin m) ↦ L a b • (ghostC a * ghostCBar b : GhostAlgebra A m)) (List.finRange m)
    dsimp only [η]
    rw [h1]
    have hlen : (List.finRange m).length = m := List.length_finRange
    let e : (Fin (List.finRange m).length → Fin m) ≃ (Fin m → Fin m) :=
      Equiv.arrowCongr (finCongr hlen) (Equiv.refl _)
    refine Fintype.sum_equiv e _ _ fun f ↦ ?_
    congr 1
    apply List.ext_get (by simp [hlen])
    intro k hk₁ hk₂
    simp [e, finCongr]
  rw [htop_sum, map_sum]
  have hpull : ∀ f : Fin m → Fin m,
      berezinIntegral
        ((List.ofFn fun a : Fin m ↦
          L a (f a) • (ghostC a * ghostCBar (f a) : GhostAlgebra A m)).prod) =
        if h : Function.Injective f then
          Equiv.Perm.sign (Equiv.ofBijective f (Finite.injective_iff_bijective.mp h)) •
            ∏ a : Fin m, L a (f a)
        else 0 := fun f ↦ by
    rw [list_prod_ofFn_smul, LinearMap.map_smul, berezinIntegral_prod_ghostC_mul_ghostCBar]
    by_cases hf : Function.Injective f
    · simp [hf, Units.smul_def, smul_eq_mul, zsmul_eq_mul, mul_comm]
    · simp [hf]
  rw [Finset.sum_congr rfl fun f _ ↦ hpull f]
  have hfilt :
      (∑ f : Fin m → Fin m,
        if h : Function.Injective f then
          Equiv.Perm.sign (Equiv.ofBijective f (Finite.injective_iff_bijective.mp h)) •
            ∏ a : Fin m, L a (f a)
        else 0) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin m ↦ Function.Injective f),
        if h : Function.Injective f then
          Equiv.Perm.sign (Equiv.ofBijective f (Finite.injective_iff_bijective.mp h)) •
            ∏ a : Fin m, L a (f a)
        else 0 :=
    (Finset.sum_subset (Finset.subset_univ _) fun f _ hnot ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      simp [hnot]).symm
  rw [hfilt, ← Matrix.det_transpose L, Matrix.det_apply]
  symm
  refine Finset.sum_nbij' (fun σ : Equiv.Perm (Fin m) ↦ (σ : Fin m → Fin m))
    (fun f ↦ if h : Function.Injective f then
      Equiv.ofBijective f (Finite.injective_iff_bijective.mp h) else 1)
    (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun σ _ ↦ by
      simp only [σ.injective, ↓reduceDIte]
      ext a; rfl)
    (fun f hf ↦ by
      have hinj := (Finset.mem_filter.mp hf).2
      simp only [hinj, ↓reduceDIte]
      ext a; rfl)
    (fun σ _ ↦ by
      simp only [σ.injective, ↓reduceDIte]
      have hp : Equiv.ofBijective (σ : Fin m → Fin m)
          (Finite.injective_iff_bijective.mp σ.injective) = σ := by
        ext a; rfl
      rw [hp]
      rfl)

private theorem berezinIntegral_list_prod_one_add_eq_zero_of_lt (l : List (Fin m))
    (hl : l.length < m) (L : Matrix (Fin m) (Fin m) A) :
    berezinIntegral
      ((l.map fun a ↦
        (1 : GhostAlgebra A m) + ∑ b : Fin m, L a b • (ghostC a * ghostCBar b)).prod) = 0 := by
  let η : Fin m → GhostAlgebra A m :=
    fun a ↦ ∑ b : Fin m, L a b • (ghostC a * ghostCBar b)
  obtain ⟨short, hshort_len, hdecomp⟩ := list_prod_one_add_decomp η l
  change berezinIntegral ((l.map fun a ↦ 1 + η a).prod) = 0
  rw [hdecomp, map_add, berezinIntegral_list_prod_quad_eq_zero_of_lt l hl L, zero_add]
  have hmap_zero : ∀ xs : List (List (Fin m)),
      (∀ s ∈ xs, s.length < m) →
      berezinIntegral ((xs.map fun s ↦ (s.map η).prod).sum) = 0 := by
    intro xs
    induction xs with
    | nil => simp
    | cons s rest ihr =>
      intro hlen
      simp only [List.map_cons, List.sum_cons, map_add]
      have hs0 := berezinIntegral_list_prod_quad_eq_zero_of_lt s
        (hlen s (List.mem_cons_self ..)) L
      have hrest0 := ihr fun t ht ↦ hlen t (List.mem_cons_of_mem _ ht)
      dsimp only [η] at hs0 ⊢
      rw [hs0, hrest0, add_zero]
  exact hmap_zero short fun s hs ↦ Nat.lt_trans (hshort_len s hs) hl

private theorem pairwise_commute_of_mem_parity_zero :
    ∀ {l : List (GhostAlgebra A m)}, (∀ x ∈ l, x ∈ ghostParity 0) → l.Pairwise Commute
  | [], _ => List.Pairwise.nil
  | x :: _tl, hl =>
    List.Pairwise.cons
      (fun y _ ↦ commute_of_mem_ghostParity_zero_left (hl x (List.mem_cons_self ..)) y)
      (pairwise_commute_of_mem_parity_zero fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))

private theorem pairwise_commute_map_one_add_row_ghostBil (L : Matrix (Fin m) (Fin m) A)
    (xs : List (Fin m)) :
    (xs.map fun a ↦
      (1 : GhostAlgebra A m) + ∑ b : Fin m, L a b • (ghostC a * ghostCBar b)).Pairwise Commute :=
  pairwise_commute_of_mem_parity_zero fun x hx ↦ by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact one_add_row_ghostBil_mem_parity_zero L a

/-- Adjugate form of the two-point Berezin Gaussian correlation (valid without invertibility of
$L$): $\int \exp(c^a \bar{c}_b L_a^b) (c^c \bar{c}_d) \, Dc D\bar{c} = (\mathrm{adj}\, L)^c_d$. -/
theorem berezinIntegral_ghostBilExp_two_point_adjugate (L : Matrix (Fin m) (Fin m) A)
    (c d : Fin m) :
    berezinIntegral (ghostBilExp L * (ghostC c * ghostCBar d)) = L.adjugate d c := by
  let η : Fin m → GhostAlgebra A m :=
    fun a ↦ ∑ b : Fin m, L a b • (ghostC a * ghostCBar b)
  let l_rest : List (Fin m) := (List.finRange m).erase c
  let R_rest : GhostAlgebra A m := (l_rest.map fun a ↦ 1 + η a).prod
  have hperm1 : List.Perm (List.finRange m) (c :: l_rest) :=
    List.perm_cons_erase (List.mem_finRange c)
  have hprod_split : ghostBilExp L = (1 + η c) * R_rest := by
    unfold ghostBilExp
    have hpm := hperm1.map fun a ↦ (1 : GhostAlgebra A m) + η a
    have heq := hpm.prod_eq' (pairwise_commute_map_one_add_row_ghostBil L (List.finRange m))
    simpa [R_rest, η] using heq
  have hcomm_rest : Commute R_rest (ghostC c * ghostCBar d) := by
    have hmem : R_rest ∈ ghostParity 0 := by
      dsimp only [R_rest]
      generalize l_rest = xs
      induction xs with
      | nil => simp [SetLike.one_mem_graded]
      | cons a tl ih =>
        simp only [List.map_cons, List.prod_cons]
        simpa using SetLike.mul_mem_graded (one_add_row_ghostBil_mem_parity_zero L a) ih
    exact commute_of_mem_ghostParity_zero_left hmem _
  have hcollapse : (1 + η c) * (ghostC c * ghostCBar d) = ghostC c * ghostCBar d := by
    rw [add_mul, one_mul, row_ghostBil_mul_ghostC_eq_zero L c d, add_zero]
  have hlhs_eq :
      ghostBilExp L * (ghostC c * ghostCBar d) = (ghostC c * ghostCBar d) * R_rest := by
    rw [hprod_split, mul_assoc, hcomm_rest.eq, ← mul_assoc, hcollapse]
  let L₁ : Matrix (Fin m) (Fin m) A := L.updateRow c (Pi.single d 1)
  let η₁ : Fin m → GhostAlgebra A m :=
    fun a ↦ ∑ b : Fin m, L₁ a b • (ghostC a * ghostCBar b)
  have hL₁_split : ghostBilExp L₁ = R_rest + (ghostC c * ghostCBar d) * R_rest := by
    unfold ghostBilExp
    have hpm := hperm1.map fun a ↦ (1 : GhostAlgebra A m) + η₁ a
    have heq := hpm.prod_eq' (pairwise_commute_map_one_add_row_ghostBil L₁ (List.finRange m))
    simp only [List.map_cons, List.prod_cons] at heq
    have hrow_c : η₁ c = ghostC c * ghostCBar d := by
      simp [η₁, L₁, Matrix.updateRow_self, Pi.single_apply]
    have hrest_eq : (l_rest.map fun a ↦ 1 + η₁ a) = (l_rest.map fun a ↦ 1 + η a) := by
      refine List.map_congr_left fun a ha ↦ ?_
      have hac : a ≠ c := (List.Nodup.mem_erase_iff (List.nodup_finRange m)).mp ha |>.1
      simp [η₁, η, L₁, Matrix.updateRow_ne hac]
    change ((List.finRange m).map fun a ↦ 1 + η₁ a).prod = _
    rw [heq, hrow_c, hrest_eq, add_mul, one_mul]
  have hlen_lt : l_rest.length < m := by
    dsimp only [l_rest]
    rw [List.length_erase_of_mem (List.mem_finRange c), List.length_finRange]
    exact Nat.sub_lt (Fin.pos c) Nat.one_pos
  have hrest_zero : berezinIntegral R_rest = 0 :=
    berezinIntegral_list_prod_one_add_eq_zero_of_lt l_rest hlen_lt L
  have hdet_L₁ : L₁.det = L.adjugate d c := by
    dsimp only [L₁]
    rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
      ← Matrix.adjugate_transpose]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hbL₁ := berezinIntegral_ghostBilExp L₁
  rw [hL₁_split, map_add, hrest_zero, zero_add, ← hlhs_eq, hdet_L₁] at hbL₁
  exact hbL₁

/-- **Section 8 two-point Berezin identity** (line 1867):
When $\det L \in A^\times$,
$\int \exp(c^a \bar{c}_b L_a^b) (c^c \bar{c}_d) \, Dc D\bar{c} =
  \left(\int \exp(c^a \bar{c}_b L_a^b) \, Dc D\bar{c}\right) (L^{-1})^c_d$. -/
theorem berezinIntegral_ghostBilExp_two_point {L : Matrix (Fin m) (Fin m) A}
    (hL : IsUnit L.det) (c d : Fin m) :
    berezinIntegral (ghostBilExp L * (ghostC c * ghostCBar d)) =
      berezinIntegral (ghostBilExp L) * (L⁻¹) d c := by
  rw [berezinIntegral_ghostBilExp_two_point_adjugate, berezinIntegral_ghostBilExp,
    Matrix.nonsing_inv_apply L hL, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
    IsUnit.mul_val_inv, one_mul]

private theorem det_two_row_update_one {c e : Fin m} (hce : c ≠ e) (u v : Fin m → A) :
    (((1 : Matrix (Fin m) (Fin m) A).updateRow c u).updateRow e v).det =
      u c * v e - u e * v c := by
  classical
  let K := ((1 : Matrix (Fin m) (Fin m) A).updateRow c u).updateRow e v
  change K.det = u c * v e - u e * v c
  rw [← Matrix.det_transpose K, Matrix.det_apply]
  let P2 : Finset (Equiv.Perm (Fin m)) := {1, Equiv.swap c e}
  have hsub : P2 ⊆ Finset.univ := Finset.subset_univ _
  have hrest0 :
      (∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ a : Fin m, Kᵀ (σ a) a) =
        ∑ σ ∈ P2, Equiv.Perm.sign σ • ∏ a : Fin m, K a (σ a) := by
    symm
    refine Finset.sum_subset hsub fun σ _ hnot ↦ ?_
    have hex : ∃ a : Fin m, a ≠ c ∧ a ≠ e ∧ σ a ≠ a := by
      by_contra hall
      push Not at hall
      apply hnot
      simp only [P2, Finset.mem_insert, Finset.mem_singleton]
      have hσc : σ c = c ∨ σ c = e := by
        by_contra hnc
        push Not at hnc
        have hfix := hall (σ c) hnc.1 hnc.2
        exact hnc.1 (σ.injective hfix)
      have hσe : σ e = c ∨ σ e = e := by
        by_contra hne_ce
        push Not at hne_ce
        have hfix := hall (σ e) hne_ce.1 hne_ce.2
        exact hne_ce.2 (σ.injective hfix)
      rcases hσc with hc_eq | hc_eq
      · left
        refine Equiv.ext fun a ↦ ?_
        by_cases hac : a = c
        · subst hac; exact hc_eq
        · by_cases hae : a = e
          · subst hae
            rcases hσe with he_eq | he_eq
            · exact False.elim (hce (σ.injective (hc_eq.trans he_eq.symm)))
            · exact he_eq
          · exact hall a hac hae
      · right
        refine Equiv.ext fun a ↦ ?_
        by_cases hac : a = c
        · subst hac; rw [hc_eq, Equiv.swap_apply_left]
        · by_cases hae : a = e
          · subst hae
            rcases hσe with he_eq | he_eq
            · rw [he_eq, Equiv.swap_apply_right]
            · exact False.elim (hce (σ.injective (hc_eq.trans he_eq.symm)))
          · rw [hall a hac hae, Equiv.swap_apply_of_ne_of_ne hac hae]
    obtain ⟨a, hac, hae, hσa⟩ := hex
    have h0 : (∏ b : Fin m, K b (σ b)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      dsimp only [K]
      rw [Matrix.updateRow_ne hae, Matrix.updateRow_ne hac, Matrix.one_apply_ne (Ne.symm hσa)]
    rw [h0, smul_zero]
  rw [hrest0]
  have h1_ne_swap : (1 : Equiv.Perm (Fin m)) ≠ Equiv.swap c e := fun h ↦ by
    have hc := congrArg (fun σ : Equiv.Perm (Fin m) ↦ σ c) h
    exact hce (by simpa using hc)
  dsimp only [P2]
  rw [Finset.sum_pair h1_ne_swap, Equiv.Perm.sign_one, one_smul, Equiv.Perm.sign_swap hce,
    Units.neg_smul, one_smul]
  have hid_prod : (∏ a : Fin m, K a ((1 : Equiv.Perm (Fin m)) a)) = u c * v e := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c),
      ← Finset.mul_prod_erase (Finset.univ.erase c) _
        (Finset.mem_erase.mpr ⟨hce.symm, Finset.mem_univ e⟩)]
    have hrem1 : (∏ a ∈ (Finset.univ.erase c).erase e, K a ((1 : Equiv.Perm (Fin m)) a)) = 1 :=
      Finset.prod_eq_one fun a ha ↦ by
        obtain ⟨hae, hac_mem⟩ := Finset.mem_erase.mp ha
        have hac := (Finset.mem_erase.mp hac_mem).1
        dsimp only [K, Equiv.Perm.coe_one, id_eq]
        rw [Matrix.updateRow_ne hae, Matrix.updateRow_ne hac, Matrix.one_apply_eq]
    have hKc : K c ((1 : Equiv.Perm (Fin m)) c) = u c := by simp [K, hce]
    have hKe : K e ((1 : Equiv.Perm (Fin m)) e) = v e := by simp [K]
    rw [hrem1, mul_one, hKc, hKe]
  have hsw_prod : (∏ a : Fin m, K a (Equiv.swap c e a)) = u e * v c := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c),
      ← Finset.mul_prod_erase (Finset.univ.erase c) _
        (Finset.mem_erase.mpr ⟨hce.symm, Finset.mem_univ e⟩)]
    have hrem1 : (∏ a ∈ (Finset.univ.erase c).erase e, K a (Equiv.swap c e a)) = 1 :=
      Finset.prod_eq_one fun a ha ↦ by
        obtain ⟨hae, hac_mem⟩ := Finset.mem_erase.mp ha
        have hac := (Finset.mem_erase.mp hac_mem).1
        rw [Equiv.swap_apply_of_ne_of_ne hac hae]
        dsimp only [K]
        rw [Matrix.updateRow_ne hae, Matrix.updateRow_ne hac, Matrix.one_apply_eq]
    have hKce : K c (Equiv.swap c e c) = u e := by simp [K, hce]
    have hKec : K e (Equiv.swap c e e) = v c := by simp [K]
    rw [hrem1, mul_one, hKce, hKec]
  rw [hid_prod, hsw_prod, sub_eq_add_neg]

/-- **Section 8 four-point Berezin identity** (line 1868):
When $\det L \in A^\times$,
$\int \exp(c^a \bar{c}_b L_a^b) (c^c \bar{c}_d c^e \bar{c}_f) \, Dc D\bar{c} =
  \left(\int \exp(c^a \bar{c}_b L_a^b) \, Dc D\bar{c}\right)
    \left((L^{-1})^c_d (L^{-1})^e_f - (L^{-1})^c_f (L^{-1})^e_d\right)$. -/
theorem berezinIntegral_ghostBilExp_four_point {L : Matrix (Fin m) (Fin m) A}
    (hL : IsUnit L.det) (c d e f : Fin m) :
    berezinIntegral (ghostBilExp L * (ghostC c * ghostCBar d * ghostC e * ghostCBar f)) =
      berezinIntegral (ghostBilExp L) *
        ((L⁻¹) d c * (L⁻¹) f e - (L⁻¹) f c * (L⁻¹) d e) := by
  classical
  by_cases hce : c = e
  · subst hce
    have h0 : (ghostC c * ghostCBar d * ghostC c * ghostCBar f : GhostAlgebra A m) = 0 := by
      calc (ghostC c * ghostCBar d * ghostC c * ghostCBar f : GhostAlgebra A m)
          = ghostC c * (ghostCBar d * ghostC c) * ghostCBar f := by simp only [mul_assoc]
        _ = -(ghostC c * ghostC c * ghostCBar d * ghostCBar f) := by
            rw [ghostCBar_mul_ghostC c d]; simp only [neg_mul, mul_neg, mul_assoc]
        _ = 0 := by simp
    rw [h0, mul_zero, map_zero]
    ring
  · let η : Fin m → GhostAlgebra A m :=
      fun a ↦ ∑ b : Fin m, L a b • (ghostC a * ghostCBar b)
    let ξc : GhostAlgebra A m := ghostC c * ghostCBar d
    let ξe : GhostAlgebra A m := ghostC e * ghostCBar f
    let l₁ : List (Fin m) := (List.finRange m).erase c
    have he_mem : e ∈ l₁ :=
      (List.Nodup.mem_erase_iff (List.nodup_finRange m)).mpr ⟨Ne.symm hce, List.mem_finRange e⟩
    let l₂ : List (Fin m) := l₁.erase e
    let R_rest : GhostAlgebra A m := (l₂.map fun a ↦ 1 + η a).prod
    have hperm2 : List.Perm (List.finRange m) (c :: e :: l₂) :=
      (List.perm_cons_erase (List.mem_finRange c)).trans
        (List.Perm.cons c (List.perm_cons_erase he_mem))
    have hsplit_L : ghostBilExp L = (1 + η c) * ((1 + η e) * R_rest) := by
      unfold ghostBilExp
      have hpm := hperm2.map fun a ↦ (1 : GhostAlgebra A m) + η a
      have heq := hpm.prod_eq' (pairwise_commute_map_one_add_row_ghostBil L (List.finRange m))
      simpa [R_rest, η] using heq
    have hmem_rest : R_rest ∈ ghostParity 0 := by
      dsimp only [R_rest]
      generalize l₂ = xs
      induction xs with
      | nil => simp [SetLike.one_mem_graded]
      | cons a tl ih =>
        simp only [List.map_cons, List.prod_cons]
        simpa using SetLike.mul_mem_graded (one_add_row_ghostBil_mem_parity_zero L a) ih
    have hc_ξc_e : Commute (1 + η e) ξc :=
      commute_of_mem_ghostParity_zero_left (one_add_row_ghostBil_mem_parity_zero L e) _
    have hc_rest_c : Commute R_rest ξc := commute_of_mem_ghostParity_zero_left hmem_rest _
    have hc_rest_e : Commute R_rest ξe := commute_of_mem_ghostParity_zero_left hmem_rest _
    have hcol_c : (1 + η c) * ξc = ξc := by
      dsimp only [ξc, η]
      rw [add_mul, one_mul, row_ghostBil_mul_ghostC_eq_zero L c d, add_zero]
    have hcol_e : (1 + η e) * ξe = ξe := by
      dsimp only [ξe, η]
      rw [add_mul, one_mul, row_ghostBil_mul_ghostC_eq_zero L e f, add_zero]
    have hlhs :
        ghostBilExp L * (ghostC c * ghostCBar d * ghostC e * ghostCBar f) =
          ξc * ξe * R_rest := by
      have h4 : ghostC c * ghostCBar d * ghostC e * ghostCBar f = ξc * ξe := by
        dsimp only [ξc, ξe]; simp only [mul_assoc]
      calc ghostBilExp L * (ghostC c * ghostCBar d * ghostC e * ghostCBar f)
          = (1 + η c) * (((1 + η e) * R_rest) * ξc) * ξe := by
              rw [h4, hsplit_L, ← mul_assoc, mul_assoc (1 + η c) ((1 + η e) * R_rest) ξc]
        _ = ((1 + η c) * ξc) * ((1 + η e) * (R_rest * ξe)) := by
            have hassoc : ∀ x y z w v : GhostAlgebra A m,
                x * (y * z * w) * v = (x * y) * (z * (w * v)) :=
              fun _ _ _ _ _ ↦ by simp only [mul_assoc]
            rw [mul_assoc (1 + η e) R_rest ξc, hc_rest_c.eq, ← mul_assoc (1 + η e) ξc R_rest,
              hc_ξc_e.eq, hassoc]
        _ = ξc * ξe * R_rest := by
            rw [hcol_c, hc_rest_e.eq, ← mul_assoc (1 + η e) ξe R_rest, hcol_e, ← mul_assoc]
    let L₂ : Matrix (Fin m) (Fin m) A :=
      (L.updateRow c (Pi.single d 1)).updateRow e (Pi.single f 1)
    let η₂ : Fin m → GhostAlgebra A m :=
      fun a ↦ ∑ b : Fin m, L₂ a b • (ghostC a * ghostCBar b)
    have hL₂_exp :
        ghostBilExp L₂ = R_rest + ξc * R_rest + ξe * R_rest + ξc * ξe * R_rest := by
      unfold ghostBilExp
      have hpm := hperm2.map fun a ↦ (1 : GhostAlgebra A m) + η₂ a
      have heq := hpm.prod_eq' (pairwise_commute_map_one_add_row_ghostBil L₂ (List.finRange m))
      simp only [List.map_cons, List.prod_cons] at heq
      have hrc : η₂ c = ξc := by
        simp [η₂, L₂, ξc, Matrix.updateRow_ne hce, Matrix.updateRow_self, Pi.single_apply]
      have hre : η₂ e = ξe := by
        simp [η₂, L₂, ξe, Matrix.updateRow_self, Pi.single_apply]
      have hrr : (l₂.map fun a ↦ 1 + η₂ a).prod = R_rest := by
        dsimp only [R_rest]
        congr 1
        refine List.map_congr_left fun a ha ↦ ?_
        have hnodup₁ : l₁.Nodup := (List.nodup_finRange m).erase c
        obtain ⟨hae, ha_l₁⟩ := (List.Nodup.mem_erase_iff hnodup₁).mp ha
        have hac : a ≠ c := (List.Nodup.mem_erase_iff (List.nodup_finRange m)).mp ha_l₁ |>.1
        simp [η₂, η, L₂, Matrix.updateRow_ne hae, Matrix.updateRow_ne hac]
      change ((List.finRange m).map fun a ↦ 1 + η₂ a).prod = _
      rw [heq, hrc, hre, hrr]
      simp only [add_mul, one_mul, mul_add, ← mul_assoc]
      abel
    have hm2 : 2 ≤ m := by
      by_contra hlt2
      apply hce
      ext; omega
    have hl₂_len : l₂.length = m - 2 := by
      dsimp only [l₂, l₁]
      rw [List.length_erase_of_mem he_mem, List.length_erase_of_mem (List.mem_finRange c),
        List.length_finRange]
      omega
    have hkill_rest : berezinIntegral R_rest = 0 :=
      berezinIntegral_list_prod_one_add_eq_zero_of_lt l₂ (by omega) L
    have hkill_single : ∀ (p q : Fin m), p ∉ l₂ →
        berezinIntegral ((ghostC p * ghostCBar q) * R_rest) = 0 := fun p q hp ↦ by
      let M' : Matrix (Fin m) (Fin m) A := L.updateRow p (Pi.single q 1)
      let η' : Fin m → GhostAlgebra A m :=
        fun a ↦ ∑ b : Fin m, M' a b • (ghostC a * ghostCBar b)
      have hp_eq : η' p = ghostC p * ghostCBar q := by
        simp [η', M', Matrix.updateRow_self, Pi.single_apply]
      have hrest_eq : (l₂.map fun a ↦ 1 + η' a).prod = R_rest := by
        dsimp only [R_rest]
        congr 1
        refine List.map_congr_left fun a ha ↦ ?_
        have hap : a ≠ p := fun h ↦ hp (h ▸ ha)
        simp [η', η, M', Matrix.updateRow_ne hap]
      have htot0 : berezinIntegral (((p :: l₂).map fun a ↦ 1 + η' a).prod) = 0 :=
        berezinIntegral_list_prod_one_add_eq_zero_of_lt (p :: l₂)
          (by simp [hl₂_len]; omega) M'
      simp only [List.map_cons, List.prod_cons, hp_eq, hrest_eq, add_mul, one_mul,
        map_add, hkill_rest, zero_add] at htot0
      exact htot0
    have hc_not_l₂ : c ∉ l₂ := fun hm ↦ by
      have hnodup₁ : l₁.Nodup := (List.nodup_finRange m).erase c
      have hm₁ := ((List.Nodup.mem_erase_iff hnodup₁).mp hm).2
      exact ((List.Nodup.mem_erase_iff (List.nodup_finRange m)).mp hm₁).1 rfl
    have he_not_l₂ : e ∉ l₂ := fun hm ↦ by
      have hnodup₁ : l₁.Nodup := (List.nodup_finRange m).erase c
      exact ((List.Nodup.mem_erase_iff hnodup₁).mp hm).1 rfl
    have hbc : berezinIntegral (ξc * R_rest) = 0 := hkill_single c d hc_not_l₂
    have hbe : berezinIntegral (ξe * R_rest) = 0 := hkill_single e f he_not_l₂
    have hbL₂ := berezinIntegral_ghostBilExp L₂
    rw [hL₂_exp, map_add, map_add, map_add, hkill_rest, hbc, hbe, zero_add, zero_add,
      zero_add, ← hlhs] at hbL₂
    rw [hbL₂, berezinIntegral_ghostBilExp]
    let K : Matrix (Fin m) (Fin m) A :=
      ((1 : Matrix (Fin m) (Fin m) A).updateRow c (fun j ↦ (L⁻¹) d j)).updateRow e
        (fun j ↦ (L⁻¹) f j)
    have hK_mul : L₂ * L⁻¹ = K := by
      have hmul_inv : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hL
      ext a j
      rw [Matrix.mul_apply]
      by_cases hae : a = e
      · subst hae
        simp [L₂, K, Matrix.updateRow_self, Pi.single_apply]
      · by_cases hac : a = c
        · subst hac
          simp [L₂, K, Matrix.updateRow_ne hce, Matrix.updateRow_self, Pi.single_apply]
        · have hrow : (∑ b : Fin m, L a b * (L⁻¹) b j) = (1 : Matrix (Fin m) (Fin m) A) a j := by
            rw [← Matrix.mul_apply, hmul_inv]
          simp [L₂, K, Matrix.updateRow_ne hae, Matrix.updateRow_ne hac, hrow]
    have hL₂_eq : L₂ = K * L := by
      calc L₂ = L₂ * (L⁻¹ * L) := by rw [Matrix.nonsing_inv_mul L hL, Matrix.mul_one]
        _ = (L₂ * L⁻¹) * L := (Matrix.mul_assoc _ _ _).symm
        _ = K * L := by rw [hK_mul]
    rw [hL₂_eq, Matrix.det_mul, det_two_row_update_one hce]
    ring

/-- **Section 8 antisymmetrized Lie-derivative action identity** (lines 1847--1856):
$$\sum_{a, k} c^a D_a^k \partial_k\left(\frac{i}{h} S\right) =
  \sum_{a, b, c, d} \frac{1}{2} f_{ab}^d c^a c^b \bar{c}_c D_d^k \partial_k \phi^c
  + \sum_{a, b} \frac{i}{h} \lambda_b c^a D_a^k \partial_k \phi^b.$$ -/
theorem sum_varC_lieDeriv_iOverHFaddeevPopovAction [Algebra ℂ A] {n : ℕ}
    {fStruct : Fin m → Fin m → Fin m → A} (hLie : IsUnimodularLieStructure fStruct)
    {D : Fin m → Fin (n + m) → FormalBRSTSeries A n m}
    (hD : ∀ a j, IsPureBosonic (D a j))
    (hD_lam : ∀ a b : Fin m, D a (Fin.natAdd n b) = 0)
    (hAct : IsFormalLieAction fStruct D)
    {f : FormalBRSTSeries A n m} (hf : IsInvariantSeries D f)
    {φ : Fin m → FormalBRSTSeries A n m} (hφ : ∀ a, IsPureBosonic (φ a)) :
    (∑ a : Fin m, ∑ k : Fin (n + m),
      varC a * D a k * partialX k (iOverHFaddeevPopovAction f φ (faddeevPopovOp D φ))) =
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
      halfSeries * ofCoeff (fStruct a b d) * varC a * varC b * varCBar c *
        faddeevPopovOp D φ d c) +
    (∑ a : Fin m, ∑ b : Fin m, iOverH * varLambda b * varC a * faddeevPopovOp D φ a b) := by
  let S := iOverHFaddeevPopovAction f φ (faddeevPopovOp D φ)
  have hf_bos : IsPureBosonic f :=
    (isFormalPowerSeriesInX_iff.mp (isInvariantSeries_iff.mp hf).1).1
  have hM_even : ∀ a : Fin m, (brstQDMultiplier a : FormalBRSTSeries A n m) ∈ paritySubmodule 0 :=
    fun a ↦ isPureBosonic_mem_paritySubmodule_zero (isPureBosonic_brstQDMultiplier a)
  have hL_bos : ∀ a b : Fin m, IsPureBosonic (faddeevPopovOp D φ a b) := by
    intro a b
    rw [faddeevPopovOp_def]
    have hsum_bos : ∀ T : Finset (Fin (n + m)),
        IsPureBosonic (∑ k ∈ T, D a k * partialX k (φ b)) := by
      intro T; classical
      induction T using Finset.induction_on with
      | empty =>
        have hz : (0 : FormalBRSTSeries A n m) = ofCoeff (0 : A) := by
          rw [← algebraMap_eq_ofCoeff, map_zero]
        rw [Finset.sum_empty, hz]; exact isPureBosonic_ofCoeff 0
      | insert k T hk ih =>
        rw [Finset.sum_insert hk]
        have hp_bos : IsPureBosonic (partialX k (φ b)) := by
          rw [isPureBosonic_iff]; intro idx; rw [partialX_coeff]
          obtain ⟨c, hc⟩ := isPureBosonic_iff.mp (hφ b) (idx.1, idx.2 + Finsupp.single k 1)
          exact ⟨((idx.2 k + 1 : ℕ) : A) * c, by rw [← hc, map_mul, Algebra.smul_def]⟩
        exact isPureBosonic_add (isPureBosonic_mul (hD a k) hp_bos) ih
    exact hsum_bos Finset.univ
  have hbos1 : IsPureBosonic (iOverH * (f + ∑ b : Fin m, varLambda b * φ b)) := by
    have hi_bos : IsPureBosonic (iOverH : FormalBRSTSeries A n m) := by
      rw [iOverH_def, iSeries_def]
      exact isPureBosonic_mul (isPureBosonic_ofCoeff _) isPureBosonic_varHInv
    have hlam_bos : ∀ T : Finset (Fin m), IsPureBosonic (∑ b ∈ T, varLambda b * φ b) := by
      intro T; classical
      induction T using Finset.induction_on with
      | empty =>
        have hz : (0 : FormalBRSTSeries A n m) = ofCoeff (0 : A) := by
          rw [← algebraMap_eq_ofCoeff, map_zero]
        rw [Finset.sum_empty, hz]; exact isPureBosonic_ofCoeff 0
      | insert b T hb ih =>
        rw [Finset.sum_insert hb, varLambda_def]
        exact isPureBosonic_add (isPureBosonic_mul (isPureBosonic_varX _) (hφ b)) ih
    exact isPureBosonic_mul hi_bos (isPureBosonic_add hf_bos (hlam_bos Finset.univ))
  have hQD_S :
      brstQD brstQDMultiplier S =
        -∑ a : Fin m, ∑ b : Fin m, iOverH * varLambda b * varC a * faddeevPopovOp D φ a b := by
    dsimp only [S]
    rw [iOverHFaddeevPopovAction_def, map_add, brstQD_of_isPureBosonic _ hbos1, zero_add,
      map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [brstQD_mul hM_even (varC a * varCBar b) (faddeevPopovOp D φ a b),
      brstQD_of_isPureBosonic _ (hL_bos a b), mul_zero, add_zero,
      brstQD_mul hM_even (varC a) (varCBar b), brstQD_varC, zero_mul, zero_add,
      seriesInvolute_eq_neg_of_mem_paritySubmodule_one (varC_mem_paritySubmodule_one a),
      brstQD_varCBar, neg_mul, neg_mul]
    congr 1
    have hm := hM_even b
    rw [brstQDMultiplier_def] at hm ⊢
    rw [(commute_of_mem_paritySubmodule_zero hm (varC a)).symm.eq]
  have hsum0 := brstQC_add_brstQD_iOverHFaddeevPopovAction_eq_zero hLie hD hD_lam hAct hf hφ
  change brstQC fStruct D S + brstQD brstQDMultiplier S = 0 at hsum0
  rw [hQD_S, ← sub_eq_add_neg, sub_eq_zero] at hsum0
  have hcont_S : ∀ d : Fin m,
      liftContractC d S = ∑ c : Fin m, varCBar c * faddeevPopovOp D φ d c := fun d ↦ by
    dsimp only [S]
    rw [iOverHFaddeevPopovAction_def, map_add, liftContractC_eq_zero_of_isPureBosonic d hbos1,
      zero_add, map_sum]
    have hinner : ∀ e : Fin m,
        liftContractC d (∑ c : Fin m, varC e * varCBar c * faddeevPopovOp D φ e c) =
          if e = d then ∑ c : Fin m, varCBar c * faddeevPopovOp D φ d c else 0 := fun e ↦ by
      rw [map_sum]
      rcases eq_or_ne e d with rfl | hed
      · simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [liftContractC_mul e (varC e * varCBar c) (faddeevPopovOp D φ e c),
          liftContractC_eq_zero_of_isPureBosonic e (hL_bos e c), mul_zero, add_zero,
          liftContractC_mul e (varC e) (varCBar c), liftContractC_varCBar (n := n) e c,
          mul_zero, add_zero, liftContractC_varC (n := n) e e]
        simp only [↓reduceIte, one_mul]
      · simp only [hed, ↓reduceIte]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rw [liftContractC_mul d (varC e * varCBar c) (faddeevPopovOp D φ e c),
          liftContractC_eq_zero_of_isPureBosonic d (hL_bos e c), mul_zero, add_zero,
          liftContractC_mul d (varC e) (varCBar c), liftContractC_varCBar (n := n) d c,
          mul_zero, add_zero, liftContractC_varC (n := n) d e]
        simp only [hed, ↓reduceIte, zero_mul]
    rw [Finset.sum_congr rfl fun e _ ↦ hinner e, Finset.sum_ite_eq' Finset.univ d]
    simp
  rw [brstQC_apply] at hsum0
  have hquad_term :
      (∑ d : Fin m,
        (-halfSeries * ∑ a : Fin m, ∑ b : Fin m, ofCoeff (fStruct a b d) * varC a * varC b) *
          liftContractC d S) =
      -∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
        halfSeries * ofCoeff (fStruct a b d) * varC a * varC b * varCBar c *
          faddeevPopovOp D φ d c := by
    have hstep1 :
        (∑ d : Fin m,
          (-halfSeries * ∑ a : Fin m, ∑ b : Fin m, ofCoeff (fStruct a b d) * varC a * varC b) *
            liftContractC d S) =
        -∑ d : Fin m, ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
          halfSeries * ofCoeff (fStruct a b d) * varC a * varC b * varCBar c *
            faddeevPopovOp D φ d c := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [hcont_S d, neg_mul, neg_mul]
      congr 1
      rw [Finset.mul_sum (s := Finset.univ) (a := halfSeries), Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum (s := Finset.univ) (a := halfSeries), Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [mul_assoc]
    have hcomm4 :
        (∑ d : Fin m, ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
          halfSeries * ofCoeff (fStruct a b d) * varC a * varC b * varCBar c *
            faddeevPopovOp D φ d c) =
        ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
          halfSeries * ofCoeff (fStruct a b d) * varC a * varC b * varCBar c *
            faddeevPopovOp D φ d c := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
    rw [hstep1, hcomm4]
  rw [hquad_term, ← sub_eq_add_neg, sub_eq_iff_eq_add] at hsum0
  change (∑ a : Fin m, ∑ k : Fin (n + m), varC a * D a k * partialX k S) = _
  rw [hsum0, add_comm]

/-- **Section 8 unimodular Lie trace vanishing** (lines 1873--1878):
When $\det L \in A^\times$ and $f_{ae}^d$ are the structure constants of a unimodular Lie algebra,
$$\int \exp(c^a \bar{c}_b L_a^b)
  \left(\sum_{a, b, c, d, e = 1}^m
    \bar{c}_b c^a c^e \bar{c}_c \cdot f_{ae}^d L_d^c \psi^b\right) Dc D\bar{c} = 0$$
(and hence also with the factor $\frac{1}{2}$ when $\frac{1}{2} \in A$). -/
theorem berezin_unimodular_lie_vanishing {L : Matrix (Fin m) (Fin m) A} (hL : IsUnit L.det)
    {fStruct : Fin m → Fin m → Fin m → A} (hLie : IsUnimodularLieStructure fStruct)
    (ψ : Fin m → A) :
    berezinIntegral
      (ghostBilExp L *
        ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, ∑ e : Fin m,
          (fStruct a e d * L d c * ψ b) •
            (ghostCBar b * ghostC a * ghostC e * ghostCBar c : GhostAlgebra A m)) = 0 := by
  obtain ⟨hskew, _, huni⟩ := isUnimodularLieStructure_iff.mp hLie
  have hmul_inv : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hL
  have hreord : ∀ a b c e : Fin m,
      (ghostCBar b * ghostC a * ghostC e * ghostCBar c : GhostAlgebra A m) =
        -(ghostC a * ghostCBar b * ghostC e * ghostCBar c) := fun a b c e ↦ by
    rw [ghostCBar_mul_ghostC a b, neg_mul, neg_mul]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, LinearMap.map_smul, hreord, mul_neg,
    map_neg, berezinIntegral_ghostBilExp_four_point hL]
  let Z := berezinIntegral (ghostBilExp L)
  have hsum_c : ∀ d x : Fin m,
      (∑ c : Fin m, L d c * (L⁻¹) c x) = if d = x then 1 else 0 := fun d x ↦ by
    have hm := congrFun (congrFun hmul_inv d) x
    simpa [Matrix.mul_apply, Matrix.one_apply] using hm
  have hinner : ∀ a b e : Fin m,
      (∑ c : Fin m, ∑ d : Fin m,
        (fStruct a e d * L d c * ψ b) •
          -(Z * ((L⁻¹) b a * (L⁻¹) c e - (L⁻¹) c a * (L⁻¹) b e))) =
      -(Z * ψ b * ((L⁻¹) b a * fStruct a e e - (L⁻¹) b e * fStruct a e a)) := fun a b e ↦ by
    rw [Finset.sum_comm]
    have hd_eval : ∀ d : Fin m,
        (∑ c : Fin m,
          (fStruct a e d * L d c * ψ b) •
            -(Z * ((L⁻¹) b a * (L⁻¹) c e - (L⁻¹) c a * (L⁻¹) b e))) =
        -(Z * ψ b * fStruct a e d *
          ((L⁻¹) b a * (if d = e then 1 else 0) - (L⁻¹) b e * (if d = a then 1 else 0))) :=
      fun d ↦ by
        simp only [smul_eq_mul]
        calc (∑ c : Fin m,
              (fStruct a e d * L d c * ψ b) *
                -(Z * ((L⁻¹) b a * (L⁻¹) c e - (L⁻¹) c a * (L⁻¹) b e)))
            = -(Z * ψ b * fStruct a e d *
                ((L⁻¹) b a * (∑ c : Fin m, L d c * (L⁻¹) c e) -
                  (L⁻¹) b e * (∑ c : Fin m, L d c * (L⁻¹) c a))) := by
              rw [Finset.mul_sum, Finset.mul_sum, mul_sub, Finset.mul_sum, Finset.mul_sum,
                ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun c _ ↦ by ring
          _ = _ := by rw [hsum_c d e, hsum_c d a]
    rw [Finset.sum_congr rfl fun d _ ↦ hd_eval d, Finset.sum_neg_distrib]
    congr 1
    have hsplit_d : ∀ d : Fin m,
        Z * ψ b * fStruct a e d *
          ((L⁻¹) b a * (if d = e then 1 else 0) - (L⁻¹) b e * (if d = a then 1 else 0)) =
        (if d = e then Z * ψ b * fStruct a e d * (L⁻¹) b a else 0) -
        (if d = a then Z * ψ b * fStruct a e d * (L⁻¹) b e else 0) := fun d ↦ by
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun d _ ↦ hsplit_d d, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' Finset.univ e, Finset.sum_ite_eq' Finset.univ a]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  trans ∑ b : Fin m, ∑ a : Fin m, ∑ e : Fin m,
      (∑ c : Fin m, ∑ d : Fin m,
        (fStruct a e d * L d c * ψ b) •
          -(Z * ((L⁻¹) b a * (L⁻¹) c e - (L⁻¹) c a * (L⁻¹) b e)))
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    exact (Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm).trans Finset.sum_comm
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun e _ ↦ hinner a b e]
    have hneg_sub : ∀ a e : Fin m,
        -(Z * ψ b * ((L⁻¹) b a * fStruct a e e - (L⁻¹) b e * fStruct a e a)) =
          Z * ψ b * ((L⁻¹) b e * fStruct a e a) - Z * ψ b * ((L⁻¹) b a * fStruct a e e) :=
      fun a e ↦ by ring
    have hrew : ∀ a : Fin m,
        (∑ e : Fin m, -(Z * ψ b * ((L⁻¹) b a * fStruct a e e - (L⁻¹) b e * fStruct a e a))) =
          (∑ e : Fin m, Z * ψ b * ((L⁻¹) b e * fStruct a e a)) -
            (∑ e : Fin m, Z * ψ b * ((L⁻¹) b a * fStruct a e e)) := fun a ↦ by
      rw [Finset.sum_congr rfl fun e _ ↦ hneg_sub a e, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun a _ ↦ hrew a, Finset.sum_sub_distrib]
    have ht1 : (∑ a : Fin m, ∑ e : Fin m, Z * ψ b * ((L⁻¹) b e * fStruct a e a)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hf : (∑ a : Fin m, Z * ψ b * ((L⁻¹) b e * fStruct a e a)) =
          Z * ψ b * (L⁻¹) b e * ∑ a : Fin m, fStruct a e a := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hf, huni e, mul_zero]
    have ht2 : (∑ a : Fin m, ∑ e : Fin m, Z * ψ b * ((L⁻¹) b a * fStruct a e e)) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hf : (∑ e : Fin m, Z * ψ b * ((L⁻¹) b a * fStruct a e e)) =
          -(Z * ψ b * (L⁻¹) b a * ∑ e : Fin m, fStruct e a e) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun e _ ↦ by rw [hskew a e e]; ring
      rw [hf, huni a, mul_zero, neg_zero]
    rw [ht1, ht2, sub_zero]

end BerezinGaussianIdentities

end Papers.arxiv_2609_05872
