module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapa Manna, Supriyo Dutta, Baby
   Bhattacharya, "Structural and Spectral Properties of Prime Order Element Graph of Finite
   Abelian Groups", arXiv:2603.19669, https://arxiv.org/abs/2603.19669v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2603_19669.CyclicPrimePower

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
import PaperLib.LinearAlgebra.Matrix.BlockDeterminant

/-!
# Spectral Properties of POE Graphs of Cyclic $p$-Power Groups

Formalizes the spectral results of Section 4 of `arXiv:2603.19669` on
`poeAddGraph (ZMod (p ^ n))` (`p` odd prime, `1 ≤ n`), building on the structural decomposition in
`Papers.arxiv_2603_19669.CyclicPrimePower`:

- **Matching-complement spectrum**: `charpoly_adjMatrix_kppMinusMatching` for
  `kppMinusMatching p`.
- **Spectral theorem**:
  `charpoly_adjMatrix_poeAddGraph_zmod_prime`, `charpoly_adjMatrix_poeAddGraph_zmod_prime_pow`,
  `spectrumMultiset_poeAddGraph_zmod_prime_pow`, and exact `eigenvalueMultiplicity` theorems for
  `0`, `p - 1`, `1`, `-1`, `-2`, `1 - p`, and the irrational quadratic roots
  `zmodPrimeQuadRootPos p` and `zmodPrimeQuadRootNeg p`.
- **Concrete witness** (Figure 2): `ZMod 25` component counts,
  degrees, and separation/adjacency witnesses.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_19669

open Polynomial SimpleGraph
open scoped Matrix

/-! ### 1. Characteristic Polynomial of `kppMinusMatching` and Spectral Factorization -/

section SpectralTheory

/-- Characteristic polynomial of `kppMinusMatching p` over `ℝ` (`1 ≤ p`), proved via the
commuting-blocks determinant identity `det [A, B; B, A] = det (A + B) * det (A - B)`. -/
theorem charpoly_adjMatrix_kppMinusMatching {p : ℕ} (hp : 1 ≤ p) [NeZero p] :
    ((kppMinusMatching p).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((p : ℝ) - 1)) *
        (Polynomial.X - Polynomial.C (1 - (p : ℝ))) *
        (Polynomial.X - 1) ^ (p - 1) * (Polynomial.X + 1) ^ (p - 1) := by
  have : Nonempty (ZMod p) := ⟨0⟩
  let B : Matrix (ZMod p) (ZMod p) ℝ := (⊤ : SimpleGraph (ZMod p)).adjMatrix ℝ
  let Bp : Matrix (ZMod p) (ZMod p) ℝ[X] := B.map Polynomial.C
  let X1 : Matrix (ZMod p) (ZMod p) ℝ[X] := (Polynomial.X : ℝ[X]) • 1
  have hcm : ((kppMinusMatching p).adjMatrix ℝ).charmatrix =
      Matrix.fromBlocks X1 (-Bp) (-Bp) X1 := by
    ext (a | a) (b | b) <;> by_cases hab : a = b <;>
      simp [X1, Bp, B, adjMatrix_apply, hab, ne_comm]
  have hcomm : Commute (-Bp) X1 :=
    (Commute.one_right _).smul_right (Polynomial.X : ℝ[X]) |>.neg_left
  have hcomm' : Commute X1 Bp := (Commute.one_left _).smul_left (Polynomial.X : ℝ[X])
  have hBchar : B.charpoly =
      (Polynomial.X - Polynomial.C ((p : ℝ) - 1)) * (Polynomial.X + 1) ^ (p - 1) := by
    rw [charpoly_adjMatrix_top (V := ZMod p) ℝ, ZMod.card, Nat.cast_sub hp, Nat.cast_one]; simp
  have hX1_sub : (X1 - Bp).det =
      (Polynomial.X - Polynomial.C ((p : ℝ) - 1)) * (Polynomial.X + 1) ^ (p - 1) := by
    have hcmB : B.charmatrix = X1 - Bp := by
      ext a b; by_cases hab : a = b <;> simp [X1, Bp, B, hab]
    rw [← hcmB]; exact hBchar
  have hX1_add : (X1 + Bp).det =
      (Polynomial.X - Polynomial.C (1 - (p : ℝ))) * (Polynomial.X - 1) ^ (p - 1) := by
    have hcmNeg : (-B).charmatrix = X1 + Bp := by
      ext a b; by_cases hab : a = b <;> simp [X1, Bp, B, hab]
    have hneg_comp : (-B).charpoly =
        (-1 : ℝ[X]) ^ Fintype.card (ZMod p) * B.charpoly.comp (-Polynomial.X) := by
      let φ : ℝ[X] →+* ℝ[X] := Polynomial.compRingHom (-Polynomial.X)
      have hmat : (-B).charmatrix = -(B.charmatrix.map φ) := by
        ext a b; by_cases hab : a = b <;> simp [φ, hab]; ring
      change ((-B).charmatrix).det = _
      rw [hmat, Matrix.det_neg, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
    rw [← hcmNeg]
    change (-B).charpoly = _
    have hp1 : (-1 : ℝ[X]) ^ p = (-1 : ℝ[X]) * (-1 : ℝ[X]) ^ (p - 1) := by
      cases p with | zero => omega | succ k => simp [pow_succ']
    rw [hneg_comp, ZMod.card, hBchar, Polynomial.mul_comp, Polynomial.sub_comp,
      Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
      Polynomial.one_comp, hp1]
    have hpow : (-1 : ℝ[X]) ^ (p - 1) * (-Polynomial.X + 1) ^ (p - 1) =
        (Polynomial.X - 1) ^ (p - 1) := by rw [← mul_pow]; congr 1; ring
    calc ((-1 : ℝ[X]) * (-1 : ℝ[X]) ^ (p - 1)) *
          ((-Polynomial.X - Polynomial.C ((p : ℝ) - 1)) * (-Polynomial.X + 1) ^ (p - 1))
        = ((-1 : ℝ[X]) * (-Polynomial.X - Polynomial.C ((p : ℝ) - 1))) *
            ((-1 : ℝ[X]) ^ (p - 1) * (-Polynomial.X + 1) ^ (p - 1)) := by ring
      _ = (Polynomial.X - Polynomial.C (1 - (p : ℝ))) * (Polynomial.X - 1) ^ (p - 1) := by
          rw [hpow, show (1 - (p : ℝ)) = -((p : ℝ) - 1) by ring, map_neg]; ring
  change (((kppMinusMatching p).adjMatrix ℝ).charmatrix).det = _
  rw [hcm, Matrix.det_fromBlocks_of_commute_bottom hcomm]
  have hprod : X1 * X1 - (-Bp) * (-Bp) = (X1 - Bp) * (X1 + Bp) := by
    rw [mul_add, sub_mul, sub_mul, hcomm'.eq]
    simp only [neg_mul, mul_neg, neg_neg]; abel
  rw [hprod, Matrix.det_mul, hX1_sub, hX1_add]; ring

private def poeZModPrimeFun (p : ℕ) : Unit ⊕ (Fin ((p - 1) / 2) × Fin 2) → ZMod p
  | .inl () => 0
  | .inr (i, b) => if b.1 = 0 then ((i.1 + 1 : ℕ) : ZMod p) else -((i.1 + 1 : ℕ) : ZMod p)

private lemma poeZModPrime_ne_zero {p : ℕ} (i : Fin ((p - 1) / 2)) :
    ((i.1 + 1 : ℕ) : ZMod p) ≠ 0 := by
  have hlt : i.1 + 1 < p := by have := i.isLt; omega
  intro h; have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at hv; omega

private lemma poeZModPrime_add_ne_zero {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (i j : Fin ((p - 1) / 2)) :
    ((i.1 + 1 : ℕ) : ZMod p) + ((j.1 + 1 : ℕ) : ZMod p) ≠ 0 := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hlt : i.1 + 1 + (j.1 + 1) < p := by have := i.isLt; have := j.isLt; omega
  intro h; have hv := congrArg ZMod.val h
  rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at hv; omega

private lemma poeZModPrime_eq_iff {p : ℕ} (i j : Fin ((p - 1) / 2)) :
    ((i.1 + 1 : ℕ) : ZMod p) = ((j.1 + 1 : ℕ) : ZMod p) ↔ i = j := by
  refine ⟨fun h ↦ Fin.ext ?_, fun h ↦ by subst h; rfl⟩
  have hi : i.1 + 1 < p := by have := i.isLt; omega
  have hj : j.1 + 1 < p := by have := j.isLt; omega
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv; omega

private noncomputable def poeZModPrimeJoinIso {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    (⊥ : SimpleGraph Unit).join (completeEquipartiteGraph ((p - 1) / 2) 2) ≃g
      poeAddGraph (ZMod p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let d := (p - 1) / 2
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  let f := poeZModPrimeFun p
  have hinj : Function.Injective f := by
    intro u v huv
    rcases u with ⟨⟩ | ⟨i, a⟩ <;> rcases v with ⟨⟩ | ⟨j, b⟩
    · rfl
    · exfalso; fin_cases b <;>
        simp only [f, poeZModPrimeFun, ↓reduceIte, Nat.one_ne_zero] at huv
      · exact poeZModPrime_ne_zero j huv.symm
      · exact poeZModPrime_ne_zero j (neg_eq_zero.mp huv.symm)
    · exfalso; fin_cases a <;>
        simp only [f, poeZModPrimeFun, ↓reduceIte, Nat.one_ne_zero] at huv
      · exact poeZModPrime_ne_zero i huv
      · exact poeZModPrime_ne_zero i (neg_eq_zero.mp huv)
    · have hpair : i = j ∧ a = b := by
        fin_cases a <;> fin_cases b <;>
          simp only [f, poeZModPrimeFun, ↓reduceIte, Nat.one_ne_zero] at huv
        · exact ⟨(poeZModPrime_eq_iff i j).mp huv, rfl⟩
        · exact absurd (eq_neg_iff_add_eq_zero.mp huv) (poeZModPrime_add_ne_zero hp hp2 i j)
        · exact absurd (eq_neg_iff_add_eq_zero.mp huv.symm) (poeZModPrime_add_ne_zero hp hp2 j i)
        · exact ⟨(poeZModPrime_eq_iff i j).mp (neg_inj.mp huv), rfl⟩
      rw [hpair.1, hpair.2]
  have hcard : Fintype.card (Unit ⊕ (Fin d × Fin 2)) = Fintype.card (ZMod p) := by
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, ZMod.card]; dsimp [d]; omega
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)
  refine ⟨e, fun {u v} ↦ ?_⟩
  change (poeAddGraph (ZMod p)).Adj (f u) (f v) ↔ _
  rw [poeAddGraph_zmod_prime_adj hp]
  rcases u with ⟨⟩ | ⟨i, a⟩ <;> rcases v with ⟨⟩ | ⟨j, b⟩
  · simp [f, poeZModPrimeFun]
  · refine iff_of_true ?_
      (by rw [SimpleGraph.join_adj]; exact Or.inr (Or.inr (Or.inl ⟨(), _, rfl, rfl⟩)))
    have hj := poeZModPrime_ne_zero j
    fin_cases b <;> simp only [f, poeZModPrimeFun, ↓reduceIte, Nat.one_ne_zero, zero_add]
    · exact ⟨hj.symm, hj⟩
    · exact ⟨(neg_ne_zero.mpr hj).symm, neg_ne_zero.mpr hj⟩
  · refine iff_of_true ?_
      (by rw [SimpleGraph.join_adj]; exact Or.inr (Or.inr (Or.inr ⟨_, (), rfl, rfl⟩)))
    have hi := poeZModPrime_ne_zero i
    fin_cases a <;> simp only [f, poeZModPrimeFun, ↓reduceIte, Nat.one_ne_zero, add_zero]
    · exact ⟨hi, hi⟩
    · exact ⟨neg_ne_zero.mpr hi, neg_ne_zero.mpr hi⟩
  · have hadj_rhs : ((⊥ : SimpleGraph Unit).join (completeEquipartiteGraph d 2)).Adj
        (.inr (i, a)) (.inr (j, b)) ↔ i ≠ j := by rw [SimpleGraph.join_adj]; simp
    rw [hadj_rhs]
    fin_cases a <;> fin_cases b <;>
      simp only [f, poeZModPrimeFun, ↓reduceIte, Nat.one_ne_zero, ne_eq]
    · exact ⟨fun h ↦ (poeZModPrime_eq_iff i j).ne.mp h.1, fun h ↦
        ⟨(poeZModPrime_eq_iff i j).ne.mpr h, poeZModPrime_add_ne_zero hp hp2 i j⟩⟩
    · exact ⟨fun h h0 ↦ h.2 (by subst h0; exact add_neg_cancel _), fun h ↦
        ⟨fun heq ↦ poeZModPrime_add_ne_zero hp hp2 i j (eq_neg_iff_add_eq_zero.mp heq),
         fun heq ↦ h ((poeZModPrime_eq_iff i j).mp (add_neg_eq_zero.mp heq))⟩⟩
    · exact ⟨fun h h0 ↦ h.2 (by subst h0; exact neg_add_cancel _), fun h ↦
        ⟨fun heq ↦ poeZModPrime_add_ne_zero hp hp2 i j (neg_eq_iff_add_eq_zero.mp heq),
         fun heq ↦ h ((poeZModPrime_eq_iff i j).mp (neg_add_eq_zero.mp heq))⟩⟩
    · exact ⟨fun h ↦ (poeZModPrime_eq_iff i j).ne.mp (neg_inj.ne.mp h.1), fun h ↦
        ⟨neg_inj.ne.mpr ((poeZModPrime_eq_iff i j).ne.mpr h),
         by rw [← neg_add, neg_eq_zero]; exact poeZModPrime_add_ne_zero hp hp2 i j⟩⟩

/-- Characteristic polynomial of `poeAddGraph (ZMod p)` for an odd prime `p`:
`X ^ ((p - 1) / 2) * (X + 2) ^ ((p - 3) / 2) * (X ^ 2 - C (p - 3) * X - C (p - 1))`. -/
theorem charpoly_adjMatrix_poeAddGraph_zmod_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    [NeZero p] [DecidableRel (poeAddGraph (ZMod p)).Adj] :
    ((poeAddGraph (ZMod p)).adjMatrix ℝ).charpoly =
      Polynomial.X ^ ((p - 1) / 2) * (Polynomial.X + 2) ^ ((p - 3) / 2) *
        (Polynomial.X ^ 2 - Polynomial.C ((p : ℝ) - 3) * Polynomial.X -
          Polynomial.C ((p : ℝ) - 1)) := by
  classical
  let d := (p - 1) / 2
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hd_pos : 1 ≤ d := by dsimp [d]; omega
  have hd_sub : d - 1 = (p - 3) / 2 := by dsimp [d]; omega
  let H := completeEquipartiteGraph d 2
  have hH_char : (H.adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((p : ℝ) - 3)) * (Polynomial.X + 2) ^ ((p - 3) / 2) *
        Polynomial.X ^ d := by
    rw [charpoly_adjMatrix_completeEquipartiteGraph (r := d) (n := 2) hd_pos (by omega), hd_sub]
    have hcoef : (((p - 3) / 2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = (p : ℝ) - 3 := by
      have : (2 * ((p - 3) / 2) : ℕ) = p - 3 := by omega
      have hcast : ((2 * ((p - 3) / 2) : ℕ) : ℝ) = ((p - 3 : ℕ) : ℝ) := congrArg Nat.cast this
      rw [Nat.cast_mul, mul_comm, Nat.cast_sub (by omega : 3 ≤ p)] at hcast
      simpa using hcast
    have h2C : Polynomial.C ((2 : ℕ) : ℝ) = (2 : ℝ[X]) := by
      rw [Nat.cast_ofNat, Polynomial.C_ofNat]
    rw [hcoef, h2C, show d * 2 - d = d by omega]
  have hHc_char : ((Hᶜ).adjMatrix ℝ).charpoly = (Polynomial.X ^ 2 - 1) ^ d := by
    let e : Fin d × Fin 2 ≃ Σ _ : Fin d, Fin 2 := (Equiv.sigmaEquivProd (Fin d) (Fin 2)).symm
    have hwithin : ∀ u v, (Hᶜ).Adj u v → (e u).1 = (e v).1 := fun u v h ↦ by
      rw [compl_adj] at h; by_contra hne; exact h.2 hne
    have hwithin' : ∀ (i : Fin d) (w₁ w₂ : Fin 2),
        (Hᶜ).Adj (e.symm ⟨i, w₁⟩) (e.symm ⟨i, w₂⟩) ↔ (⊤ : SimpleGraph (Fin 2)).Adj w₁ w₂ :=
      fun i w₁ w₂ ↦ by simp [H, e, compl_adj, top_adj, Prod.ext_iff]
    rw [charpoly_adjMatrix_of_fiberIso Hᶜ (fun _ ↦ (⊤ : SimpleGraph (Fin 2))) e hwithin hwithin',
      Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      charpoly_adjMatrix_top (V := Fin 2) ℝ, Fintype.card_fin]
    norm_num; congr 1; ring
  rw [← (poeZModPrimeJoinIso hp hp2).charpoly_adjMatrix_eq ℝ,
    charpoly_adjMatrix_join_bot_left H ℝ, hH_char, hHc_char]
  have hcomp : ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ d).comp (-Polynomial.X - 1) =
      Polynomial.X ^ d * (Polynomial.X + 2) ^ d := by
    rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.one_comp, ← mul_pow]; congr 1; ring
  have hsign : (-1 : ℝ[X]) ^ Fintype.card (Fin d × Fin 2) = 1 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm d 2, pow_mul]; norm_num
  have hpow2 : (Polynomial.X + 2 : ℝ[X]) ^ d =
      (Polynomial.X + 2) ^ ((p - 3) / 2) * (Polynomial.X + 2) := by
    rw [show d = (p - 3) / 2 + 1 by dsimp [d]; omega, pow_add, pow_one]
  have hC : Polynomial.C ((p : ℝ) - 1) = Polynomial.C ((p : ℝ) - 3) + 2 := by
    rw [← Polynomial.C_ofNat (R := ℝ) 2, ← map_add]; congr 1; ring
  rw [Fintype.card_unit, Nat.sub_self, pow_zero, one_mul, Nat.cast_one, hcomp, hsign,
    mul_one, hpow2, hC]; ring

/-- Characteristic polynomial of `poeAddGraph (ZMod (p ^ n))` for an odd prime `p` and `1 ≤ n`. -/
theorem charpoly_adjMatrix_poeAddGraph_zmod_prime_pow {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn : 1 ≤ n) [NeZero p] [DecidableRel (poeAddGraph (ZMod (p ^ n))).Adj] :
    ((poeAddGraph (ZMod (p ^ n))).adjMatrix ℝ).charpoly =
      Polynomial.X ^ ((p - 1) / 2) * (Polynomial.X + 2) ^ ((p - 3) / 2) *
        (Polynomial.X ^ 2 - Polynomial.C ((p : ℝ) - 3) * Polynomial.X -
          Polynomial.C ((p : ℝ) - 1)) *
        ((Polynomial.X - Polynomial.C ((p : ℝ) - 1)) *
          (Polynomial.X - Polynomial.C (1 - (p : ℝ))) *
          (Polynomial.X - 1) ^ (p - 1) * (Polynomial.X + 1) ^ (p - 1)) ^
          ((p ^ n - p) / (2 * p)) := by
  classical
  let G := poeAddGraph (ZMod (p ^ n))
  let c₀ : G.ConnectedComponent := G.connectedComponentMk 0
  rw [charpoly_adjMatrix_of_fiberIso G (fun c : G.ConnectedComponent ↦ c.toSimpleGraph)
      G.verticesEquivSigmaConnectedComponent
      (fun u v hadj ↦ ConnectedComponent.sound hadj.reachable) (fun _ _ _ ↦ Iff.rfl),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀),
    (zeroComponentIsoPoeAddGraphZModPrime hp hn).charpoly_adjMatrix_eq ℝ,
    charpoly_adjMatrix_poeAddGraph_zmod_prime hp hp2]
  have hconst : ∀ c ∈ Finset.univ.erase c₀, (c.toSimpleGraph.adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((p : ℝ) - 1)) * (Polynomial.X - Polynomial.C (1 - (p : ℝ))) *
        (Polynomial.X - 1) ^ (p - 1) * (Polynomial.X + 1) ^ (p - 1) := fun c hc ↦ by
    rw [(higherComponentIsoKppMinusMatching hp hp2 hn
      (Finset.mem_erase.mp hc).1).charpoly_adjMatrix_eq ℝ,
      charpoly_adjMatrix_kppMinusMatching (by omega : 1 ≤ p)]
  have hcard : (Finset.univ.erase c₀).card = (p ^ n - p) / (2 * p) := by
    rw [← ncard_higherComponents_poeAddGraph_zmod_prime_pow hp hp2 hn,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext c; simp [Finset.mem_erase, c₀, G]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const, hcard]

/-- Larger irrational root of `x ^ 2 - (p - 3) * x - (p - 1) = 0`. -/
noncomputable def zmodPrimeQuadRootPos (p : ℕ) : ℝ :=
  (((p : ℝ) - 3) + Real.sqrt (((p : ℝ) - 1) ^ 2 + 4)) / 2

/-- Smaller irrational root of `x ^ 2 - (p - 3) * x - (p - 1) = 0`. -/
noncomputable def zmodPrimeQuadRootNeg (p : ℕ) : ℝ :=
  (((p : ℝ) - 3) - Real.sqrt (((p : ℝ) - 1) ^ 2 + 4)) / 2

private lemma sqrt_discriminant_irrational {p : ℕ} (hp : 3 ≤ p) :
    Irrational (Real.sqrt (((p : ℝ) - 1) ^ 2 + 4)) := by
  let m : ℕ := (p - 1) ^ 2 + 4
  have hm_cast : (m : ℝ) = ((p : ℝ) - 1) ^ 2 + 4 := by
    dsimp [m]; rw [Nat.cast_add, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    norm_num
  rw [← hm_cast, irrational_sqrt_natCast_iff]
  rintro ⟨r, hr⟩
  have hsq : p ^ 2 = (p - 1) ^ 2 + 2 * (p - 1) + 1 := by zify [show 1 ≤ p by omega]; ring
  have h1 : (p - 1) ^ 2 < r * r := by dsimp [m] at hr; omega
  have h2 : r * r < p ^ 2 := by dsimp [m] at hr; omega
  have : p - 1 < r := by nlinarith
  have : r < p := by nlinarith
  omega

/-- For `3 ≤ p`, `zmodPrimeQuadRootPos p` is irrational. -/
theorem irrational_zmodPrimeQuadRootPos {p : ℕ} (hp : 3 ≤ p) :
    Irrational (zmodPrimeQuadRootPos p) := by
  have h := (sqrt_discriminant_irrational hp).ratCast_add ((p : ℚ) - 3)
  have h1 : (((p : ℚ) - 3 : ℚ) : ℝ) + Real.sqrt (((p : ℝ) - 1) ^ 2 + 4) =
      ((p : ℝ) - 3) + Real.sqrt (((p : ℝ) - 1) ^ 2 + 4) := by push_cast; rfl
  simpa [zmodPrimeQuadRootPos, ← h1] using h.div_ratCast (by norm_num : (2 : ℚ) ≠ 0)

/-- For `3 ≤ p`, `zmodPrimeQuadRootNeg p` is irrational. -/
theorem irrational_zmodPrimeQuadRootNeg {p : ℕ} (hp : 3 ≤ p) :
    Irrational (zmodPrimeQuadRootNeg p) := by
  have h := (sqrt_discriminant_irrational hp).ratCast_sub ((p : ℚ) - 3)
  have h1 : (((p : ℚ) - 3 : ℚ) : ℝ) - Real.sqrt (((p : ℝ) - 1) ^ 2 + 4) =
      ((p : ℝ) - 3) - Real.sqrt (((p : ℝ) - 1) ^ 2 + 4) := by push_cast; rfl
  simpa [zmodPrimeQuadRootNeg, ← h1] using h.div_ratCast (by norm_num : (2 : ℚ) ≠ 0)

/-- The two quadratic roots `zmodPrimeQuadRootPos p` and `zmodPrimeQuadRootNeg p` are distinct. -/
theorem zmodPrimeQuadRootPos_ne_neg {p : ℕ} :
    zmodPrimeQuadRootPos p ≠ zmodPrimeQuadRootNeg p := by
  have hs : 0 < Real.sqrt (((p : ℝ) - 1) ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  intro h; dsimp [zmodPrimeQuadRootPos, zmodPrimeQuadRootNeg] at h; linarith

/-- Linear factorization of `X ^ 2 - C (p - 3) * X - C (p - 1)` over `ℝ`. -/
theorem zmodPrimeQuadPoly_eq_mul (p : ℕ) :
    Polynomial.X ^ 2 - Polynomial.C ((p : ℝ) - 3) * Polynomial.X - Polynomial.C ((p : ℝ) - 1) =
      (Polynomial.X - Polynomial.C (zmodPrimeQuadRootPos p)) *
        (Polynomial.X - Polynomial.C (zmodPrimeQuadRootNeg p)) := by
  have hsq : Real.sqrt (((p : ℝ) - 1) ^ 2 + 4) ^ 2 = ((p : ℝ) - 1) ^ 2 + 4 :=
    Real.sq_sqrt (by positivity)
  have hsum : zmodPrimeQuadRootPos p + zmodPrimeQuadRootNeg p = (p : ℝ) - 3 := by
    dsimp [zmodPrimeQuadRootPos, zmodPrimeQuadRootNeg]; ring
  have hprod : zmodPrimeQuadRootPos p * zmodPrimeQuadRootNeg p = -((p : ℝ) - 1) := by
    dsimp [zmodPrimeQuadRootPos, zmodPrimeQuadRootNeg]
    calc ((((p : ℝ) - 3) + Real.sqrt (((p : ℝ) - 1) ^ 2 + 4)) / 2) *
          ((((p : ℝ) - 3) - Real.sqrt (((p : ℝ) - 1) ^ 2 + 4)) / 2)
        = (((p : ℝ) - 3) ^ 2 - Real.sqrt (((p : ℝ) - 1) ^ 2 + 4) ^ 2) / 4 := by ring
      _ = (((p : ℝ) - 3) ^ 2 - (((p : ℝ) - 1) ^ 2 + 4)) / 4 := by rw [hsq]
      _ = -((p : ℝ) - 1) := by ring
  calc Polynomial.X ^ 2 - Polynomial.C ((p : ℝ) - 3) * Polynomial.X - Polynomial.C ((p : ℝ) - 1)
      = Polynomial.X ^ 2 - Polynomial.C (zmodPrimeQuadRootPos p + zmodPrimeQuadRootNeg p) *
          Polynomial.X + Polynomial.C (zmodPrimeQuadRootPos p * zmodPrimeQuadRootNeg p) := by
          rw [hsum, hprod, map_neg]; ring
    _ = (Polynomial.X - Polynomial.C (zmodPrimeQuadRootPos p)) *
          (Polynomial.X - Polynomial.C (zmodPrimeQuadRootNeg p)) := by rw [map_add, map_mul]; ring

private lemma roots_X_sub_C_pow (c : ℝ) (k : ℕ) :
    ((Polynomial.X - Polynomial.C c) ^ k).roots = Multiset.replicate k c := by
  rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

private lemma roots_X_add_C_pow (c : ℝ) (k : ℕ) :
    ((Polynomial.X + Polynomial.C c) ^ k).roots = Multiset.replicate k (-c) := by
  rw [show Polynomial.X + Polynomial.C c = Polynomial.X - Polynomial.C (-c) by rw [map_neg]; ring,
    roots_X_sub_C_pow]

/-- Exact real adjacency spectrum multiset of `poeAddGraph (ZMod (p ^ n))` (`p` odd prime,
`1 ≤ n`). -/
theorem spectrumMultiset_poeAddGraph_zmod_prime_pow {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn : 1 ≤ n) [NeZero p] [DecidableRel (poeAddGraph (ZMod (p ^ n))).Adj] :
    (poeAddGraph (ZMod (p ^ n))).spectrumMultiset =
      Multiset.replicate ((p - 1) / 2) 0 +
      Multiset.replicate ((p - 3) / 2) (-2) +
      Multiset.replicate ((p ^ n - p) / (2 * p)) ((p : ℝ) - 1) +
      Multiset.replicate ((p ^ n - p) / (2 * p)) (1 - (p : ℝ)) +
      Multiset.replicate ((p - 1) * ((p ^ n - p) / (2 * p))) 1 +
      Multiset.replicate ((p - 1) * ((p ^ n - p) / (2 * p))) (-1) +
      {zmodPrimeQuadRootPos p, zmodPrimeQuadRootNeg p} := by
  let m : ℕ := (p ^ n - p) / (2 * p)
  have hchar := charpoly_adjMatrix_poeAddGraph_zmod_prime_pow hp hp2 hn
  rw [zmodPrimeQuadPoly_eq_mul p] at hchar
  have h2C : (2 : ℝ[X]) = Polynomial.C 2 := (Polynomial.C_ofNat (R := ℝ) 2).symm
  have h1C : (1 : ℝ[X]) = Polynomial.C 1 := by simp
  have hre : ((poeAddGraph (ZMod (p ^ n))).adjMatrix ℝ).charpoly =
      Polynomial.X ^ ((p - 1) / 2) * (Polynomial.X + Polynomial.C 2) ^ ((p - 3) / 2) *
        (Polynomial.X - Polynomial.C ((p : ℝ) - 1)) ^ m *
        (Polynomial.X - Polynomial.C (1 - (p : ℝ))) ^ m *
        (Polynomial.X - Polynomial.C 1) ^ ((p - 1) * m) *
        (Polynomial.X + Polynomial.C 1) ^ ((p - 1) * m) *
        ((Polynomial.X - Polynomial.C (zmodPrimeQuadRootPos p)) *
          (Polynomial.X - Polynomial.C (zmodPrimeQuadRootNeg p))) := by
    rw [hchar, ← h2C, ← h1C]; simp only [m]
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
  have hxpow : ∀ k : ℕ, (Polynomial.X : ℝ[X]) ^ k ≠ 0 :=
    fun k ↦ (Polynomial.monic_X_pow k).ne_zero
  have hne : ∀ (c : ℝ) (k : ℕ), (Polynomial.X - Polynomial.C c : ℝ[X]) ^ k ≠ 0 :=
    fun c k ↦ ((Polynomial.monic_X_sub_C c).pow k).ne_zero
  have hne' : ∀ (c : ℝ) (k : ℕ), (Polynomial.X + Polynomial.C c : ℝ[X]) ^ k ≠ 0 :=
    fun c k ↦ ((Polynomial.monic_X_add_C c).pow k).ne_zero
  have hq : (Polynomial.X - Polynomial.C (zmodPrimeQuadRootPos p)) *
      (Polynomial.X - Polynomial.C (zmodPrimeQuadRootNeg p)) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  have hp01 := mul_ne_zero (hxpow ((p - 1) / 2)) (hne' 2 ((p - 3) / 2))
  have hp02 := mul_ne_zero hp01 (hne ((p : ℝ) - 1) m)
  have hp03 := mul_ne_zero hp02 (hne (1 - (p : ℝ)) m)
  have hp04 := mul_ne_zero hp03 (hne 1 ((p - 1) * m))
  have hp05 := mul_ne_zero hp04 (hne' 1 ((p - 1) * m))
  rw [spectrumMultiset_def, hre, Polynomial.roots_mul (mul_ne_zero hp05 hq),
    Polynomial.roots_mul hp05, Polynomial.roots_mul hp04, Polynomial.roots_mul hp03,
    Polynomial.roots_mul hp02, Polynomial.roots_mul hp01, Polynomial.roots_mul hq,
    Polynomial.roots_X_pow, roots_X_add_C_pow, roots_X_sub_C_pow, roots_X_sub_C_pow,
    roots_X_sub_C_pow, roots_X_add_C_pow, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Multiset.nsmul_singleton, Multiset.singleton_add]
  rfl

/-- Exact eigenvalue multiplicity formula in `poeAddGraph (ZMod (p ^ n))` (`p` odd prime,
`1 ≤ n`). -/
theorem eigenvalueMultiplicity_poeAddGraph_zmod_prime_pow {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn : 1 ≤ n) [NeZero p] [DecidableRel (poeAddGraph (ZMod (p ^ n))).Adj] (θ : ℝ) :
    (poeAddGraph (ZMod (p ^ n))).eigenvalueMultiplicity θ =
      (if θ = 0 then (p - 1) / 2 else 0) +
      (if θ = -2 then (p - 3) / 2 else 0) +
      (if θ = (p : ℝ) - 1 then (p ^ n - p) / (2 * p) else 0) +
      (if θ = 1 - (p : ℝ) then (p ^ n - p) / (2 * p) else 0) +
      (if θ = 1 then (p - 1) * ((p ^ n - p) / (2 * p)) else 0) +
      (if θ = -1 then (p - 1) * ((p ^ n - p) / (2 * p)) else 0) +
      (if θ = zmodPrimeQuadRootPos p then 1 else 0) +
      (if θ = zmodPrimeQuadRootNeg p then 1 else 0) := by
  rw [eigenvalueMultiplicity_def, spectrumMultiset_poeAddGraph_zmod_prime_pow hp hp2 hn]
  simp only [Multiset.count_add, Multiset.count_replicate,
    show ({zmodPrimeQuadRootPos p, zmodPrimeQuadRootNeg p} : Multiset ℝ) =
      {zmodPrimeQuadRootPos p} + {zmodPrimeQuadRootNeg p} from rfl, Multiset.count_singleton]
  simp_rw [eq_comm (a := θ)]; ring

private lemma eigenvalueMultiplicity_ratCast {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hn : 1 ≤ n)
    [NeZero p] [DecidableRel (poeAddGraph (ZMod (p ^ n))).Adj] (q : ℚ) :
    (poeAddGraph (ZMod (p ^ n))).eigenvalueMultiplicity (q : ℝ) =
      (if (q : ℝ) = 0 then (p - 1) / 2 else 0) +
      (if (q : ℝ) = -2 then (p - 3) / 2 else 0) +
      (if (q : ℝ) = (p : ℝ) - 1 then (p ^ n - p) / (2 * p) else 0) +
      (if (q : ℝ) = 1 - (p : ℝ) then (p ^ n - p) / (2 * p) else 0) +
      (if (q : ℝ) = 1 then (p - 1) * ((p ^ n - p) / (2 * p)) else 0) +
      (if (q : ℝ) = -1 then (p - 1) * ((p ^ n - p) / (2 * p)) else 0) := by
  have h1 : (q : ℝ) ≠ zmodPrimeQuadRootPos p := fun h ↦ irrational_zmodPrimeQuadRootPos hp2 ⟨q, h⟩
  have h2 : (q : ℝ) ≠ zmodPrimeQuadRootNeg p := fun h ↦ irrational_zmodPrimeQuadRootNeg hp2 ⟨q, h⟩
  rw [eigenvalueMultiplicity_poeAddGraph_zmod_prime_pow hp hp2 hn,
    ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
    add_zero, add_zero]

/-- Multiplicity of `0` as an eigenvalue of `poeAddGraph (ZMod (p ^ n))` (`p` odd prime, `1 ≤ n`):
`(p - 1) / 2`. -/
theorem eigenvalueMultiplicity_poeAddGraph_zmod_prime_pow_zero {p n : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) (hn : 1 ≤ n) [NeZero p] [DecidableRel (poeAddGraph (ZMod (p ^ n))).Adj] :
    (poeAddGraph (ZMod (p ^ n))).eigenvalueMultiplicity 0 = (p - 1) / 2 := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp2
  have h := eigenvalueMultiplicity_ratCast (n := n) hp hp2 hn 0
  norm_num at h; simp only [show (0 : ℝ) ≠ (p : ℝ) - 1 by linarith,
    show (0 : ℝ) ≠ 1 - (p : ℝ) by linarith, ↓reduceIte] at h; omega

/-- Multiplicity of `p - 1` as an eigenvalue of `poeAddGraph (ZMod (p ^ n))` (`p` odd prime,
`1 ≤ n`): `(p ^ n - p) / (2 * p)`. -/
theorem eigenvalueMultiplicity_poeAddGraph_zmod_prime_pow_sub_one {p n : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) (hn : 1 ≤ n) [NeZero p] [DecidableRel (poeAddGraph (ZMod (p ^ n))).Adj] :
    (poeAddGraph (ZMod (p ^ n))).eigenvalueMultiplicity ((p : ℝ) - 1) =
      (p ^ n - p) / (2 * p) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp2
  have h := eigenvalueMultiplicity_ratCast (n := n) hp hp2 hn ((p : ℚ) - 1); push_cast at h
  simp only [show (p : ℝ) - 1 ≠ 0 by linarith, show (p : ℝ) - 1 ≠ -2 by linarith,
    show (p : ℝ) - 1 ≠ 1 - (p : ℝ) by linarith, show (p : ℝ) - 1 ≠ 1 by linarith,
    show (p : ℝ) - 1 ≠ -1 by linarith, ↓reduceIte] at h; omega

/-- Multiplicity of `1` as an eigenvalue of `poeAddGraph (ZMod (p ^ n))` (`p` odd prime, `1 ≤ n`):
`(p - 1) * ((p ^ n - p) / (2 * p))`. -/
theorem eigenvalueMultiplicity_poeAddGraph_zmod_prime_pow_one {p n : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) (hn : 1 ≤ n) [NeZero p] [DecidableRel (poeAddGraph (ZMod (p ^ n))).Adj] :
    (poeAddGraph (ZMod (p ^ n))).eigenvalueMultiplicity 1 =
      (p - 1) * ((p ^ n - p) / (2 * p)) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp2
  have h := eigenvalueMultiplicity_ratCast (n := n) hp hp2 hn 1
  norm_num at h; simp only [show (1 : ℝ) ≠ (p : ℝ) - 1 by linarith,
    show (1 : ℝ) ≠ 1 - (p : ℝ) by linarith, ↓reduceIte] at h; omega

/-- Multiplicity of `-1` as an eigenvalue of `poeAddGraph (ZMod (p ^ n))` (`p` odd prime,
`1 ≤ n`): `(p - 1) * ((p ^ n - p) / (2 * p))`. -/
theorem eigenvalueMultiplicity_poeAddGraph_zmod_prime_pow_neg_one {p n : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) (hn : 1 ≤ n) [NeZero p] [DecidableRel (poeAddGraph (ZMod (p ^ n))).Adj] :
    (poeAddGraph (ZMod (p ^ n))).eigenvalueMultiplicity (-1) =
      (p - 1) * ((p ^ n - p) / (2 * p)) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp2
  have h := eigenvalueMultiplicity_ratCast (n := n) hp hp2 hn (-1)
  norm_num at h; simp only [show (-1 : ℝ) ≠ (p : ℝ) - 1 by linarith,
    show (-1 : ℝ) ≠ 1 - (p : ℝ) by linarith, ↓reduceIte] at h; omega

/-- Multiplicity of `-2` as an eigenvalue of `poeAddGraph (ZMod (p ^ n))` (`p` odd prime,
`5 ≤ p`, `1 ≤ n`): `(p - 3) / 2`. -/
theorem eigenvalueMultiplicity_poeAddGraph_zmod_prime_pow_neg_two {p n : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hn : 1 ≤ n) [NeZero p] [DecidableRel (poeAddGraph (ZMod (p ^ n))).Adj] :
    (poeAddGraph (ZMod (p ^ n))).eigenvalueMultiplicity (-2) = (p - 3) / 2 := by
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have h := eigenvalueMultiplicity_ratCast (n := n) hp (by omega) hn (-2)
  norm_num at h; simp only [show (-2 : ℝ) ≠ (p : ℝ) - 1 by linarith,
    show (-2 : ℝ) ≠ 1 - (p : ℝ) by linarith, ↓reduceIte] at h; omega

/-- Multiplicity of `1 - p` as an eigenvalue of `poeAddGraph (ZMod (p ^ n))` (`p` odd prime,
`5 ≤ p`, `1 ≤ n`): `(p ^ n - p) / (2 * p)`. -/
theorem eigenvalueMultiplicity_poeAddGraph_zmod_prime_pow_one_sub {p n : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hn : 1 ≤ n) [NeZero p] [DecidableRel (poeAddGraph (ZMod (p ^ n))).Adj] :
    (poeAddGraph (ZMod (p ^ n))).eigenvalueMultiplicity (1 - (p : ℝ)) =
      (p ^ n - p) / (2 * p) := by
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have h := eigenvalueMultiplicity_ratCast (n := n) hp (by omega) hn (1 - (p : ℚ))
  push_cast at h
  simp only [show 1 - (p : ℝ) ≠ 0 by linarith, show 1 - (p : ℝ) ≠ -2 by linarith,
    show 1 - (p : ℝ) ≠ (p : ℝ) - 1 by linarith, show 1 - (p : ℝ) ≠ 1 by linarith,
    show 1 - (p : ℝ) ≠ -1 by linarith, ↓reduceIte] at h; omega

/-- At `p = 3`, `-2 = 1 - p` combines in `poeAddGraph (ZMod (3 ^ n))` (`1 ≤ n`) with total
multiplicity `(3 ^ n - 3) / 6`. -/
theorem eigenvalueMultiplicity_poeAddGraph_zmod_three_pow_neg_two {n : ℕ} (hn : 1 ≤ n)
    [DecidableRel (poeAddGraph (ZMod (3 ^ n))).Adj] :
    (poeAddGraph (ZMod (3 ^ n))).eigenvalueMultiplicity (-2) = (3 ^ n - 3) / 6 := by
  have h := eigenvalueMultiplicity_ratCast (n := n) Nat.prime_three (by omega) hn (-2)
  norm_num at h; exact h

private lemma eigenvalueMultiplicity_irrational {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn : 1 ≤ n) [NeZero p] [DecidableRel (poeAddGraph (ZMod (p ^ n))).Adj]
    {r : ℝ} (hr : Irrational r) :
    (poeAddGraph (ZMod (p ^ n))).eigenvalueMultiplicity r =
      (if r = zmodPrimeQuadRootPos p then 1 else 0) +
      (if r = zmodPrimeQuadRootNeg p then 1 else 0) := by
  have hrat : ∀ q : ℚ, r ≠ (q : ℝ) := fun q heq ↦ hr ⟨q, heq.symm⟩
  have h0 := hrat 0; have hm2 := hrat (-2); have hp1 := hrat ((p : ℚ) - 1)
  have h1p := hrat (1 - (p : ℚ)); have h1 := hrat 1; have hm1 := hrat (-1)
  norm_num at h0 hm2 hp1 h1p h1 hm1
  rw [eigenvalueMultiplicity_poeAddGraph_zmod_prime_pow hp hp2 hn]
  simp only [h0, hm2, hp1, h1p, h1, hm1, ↓reduceIte, zero_add]

/-- Both irrational quadratic roots `zmodPrimeQuadRootPos p` and `zmodPrimeQuadRootNeg p` appear
with multiplicity `1` in the spectrum of `poeAddGraph (ZMod (p ^ n))` (`p` odd prime, `1 ≤ n`). -/
theorem eigenvalueMultiplicity_poeAddGraph_zmod_prime_pow_quadRoots {p n : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) (hn : 1 ≤ n) [NeZero p] [DecidableRel (poeAddGraph (ZMod (p ^ n))).Adj] :
    (poeAddGraph (ZMod (p ^ n))).eigenvalueMultiplicity (zmodPrimeQuadRootPos p) = 1 ∧
    (poeAddGraph (ZMod (p ^ n))).eigenvalueMultiplicity (zmodPrimeQuadRootNeg p) = 1 := by
  have hne := zmodPrimeQuadRootPos_ne_neg (p := p)
  exact ⟨by
    rw [eigenvalueMultiplicity_irrational hp hp2 hn (irrational_zmodPrimeQuadRootPos hp2)]
    simp [hne], by
    rw [eigenvalueMultiplicity_irrational hp hp2 hn (irrational_zmodPrimeQuadRootNeg hp2)]
    simp [hne.symm]⟩

end SpectralTheory

/-! ### 2. Concrete Witness on $\Gamma(\mathbb{Z}_{25})$ -/

section ZMod25Witness

private lemma five_nsmul_add_eq_zero_of_adj_zmod_25 {u v : ZMod 25}
    (hadj : (poeAddGraph (ZMod 25)).Adj u v) : 5 • (u + v) = 0 := by
  have hp := ((poeAddGraph_adj u v).mp hadj).2
  have hdvd : addOrderOf (u + v) ∣ 5 ^ 2 := by
    simpa [show (5 ^ 2 : ℕ) = 25 by norm_num] using addOrderOf_dvd_card (x := u + v)
  have h5 : addOrderOf (u + v) = 5 :=
    (Nat.prime_five.eq_one_or_self_of_dvd _ (hp.dvd_of_dvd_pow hdvd)).resolve_left hp.ne_one
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [h5])

private lemma five_nsmul_eq_zero_of_reachable_zero_zmod_25 {x : ZMod 25}
    (hr : (poeAddGraph (ZMod 25)).Reachable x 0) : 5 • x = 0 := by
  obtain ⟨w⟩ := hr
  suffices ∀ {a b : ZMod 25} (q : (poeAddGraph (ZMod 25)).Walk a b),
      5 • b = 0 → 5 • a = 0 from this w (smul_zero 5)
  intro a b q
  induction q with
  | nil => exact fun h ↦ h
  | @cons u v _ hadj _ ih =>
    intro h
    have huv := five_nsmul_add_eq_zero_of_adj_zmod_25 hadj
    rw [smul_add, ih h, add_zero] at huv
    exact huv

private lemma addOrderOf_six_zmod_25 : addOrderOf (6 : ZMod 25) = 5 ^ 2 := by
  change addOrderOf ((6 : ℕ) : ZMod 25) = 5 ^ 2
  rw [ZMod.addOrderOf_coe _ (by norm_num)]; norm_num

private lemma addOrderOf_two_zmod_25 : addOrderOf (2 : ZMod 25) = 5 ^ 2 := by
  change addOrderOf ((2 : ℕ) : ZMod 25) = 5 ^ 2
  rw [ZMod.addOrderOf_coe _ (by norm_num)]; norm_num

private lemma card_higherComponent_zmod_25 {x : ZMod 25} (hord : addOrderOf x = 5 ^ 2) :
    Nat.card ((poeAddGraph (ZMod 25)).connectedComponentMk x) = 10 := by
  have hcne : (poeAddGraph (ZMod (5 ^ 2))).connectedComponentMk x ≠
      (poeAddGraph (ZMod (5 ^ 2))).connectedComponentMk 0 := fun h ↦ by
    have hpx : 5 • x = 0 :=
      five_nsmul_eq_zero_of_reachable_zero_zmod_25 (ConnectedComponent.exact h)
    have hdvd := hord ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpx; norm_num at hdvd
  simpa [show (5 ^ 2 : ℕ) = 25 by norm_num] using ((structure_theorem_poeAddGraph_zmod_prime_pow
    (n := 2) Nat.prime_five (by omega) le_rfl).2.2.2.2 _ hcne).2.2.2.2.2

/-- `poeAddGraph (ZMod 25)` has exactly `3` connected components. -/
theorem card_connectedComponent_poeAddGraph_zmod_25 :
    Fintype.card (poeAddGraph (ZMod 25)).ConnectedComponent = 3 := by
  classical
  let G := poeAddGraph (ZMod (5 ^ 2))
  let c₀ := G.connectedComponentMk 0
  have hsub : Fintype.card {c : G.ConnectedComponent // c ≠ c₀} = 2 := by
    rw [← Nat.card_eq_fintype_card,
      ncard_higherComponents_poeAddGraph_zmod_prime_pow Nat.prime_five (by omega) (by omega)]
    norm_num
  have hsum : Fintype.card {c : G.ConnectedComponent // c ≠ c₀} + 1 =
      Fintype.card G.ConnectedComponent := by
    rw [Fintype.card_subtype, show (Finset.univ.filter fun c : G.ConnectedComponent ↦ c ≠ c₀) =
      Finset.univ.erase c₀ by ext c; simp, Finset.card_erase_add_one (Finset.mem_univ c₀),
      Finset.card_univ]
  simpa [G, show (5 ^ 2 : ℕ) = 25 by norm_num] using
    (show Fintype.card G.ConnectedComponent = 3 by omega)

/-- The component of `0` in `poeAddGraph (ZMod 25)` has `5` vertices. -/
theorem card_zeroComponent_poeAddGraph_zmod_25 :
    Nat.card ((poeAddGraph (ZMod 25)).connectedComponentMk 0) = 5 := by
  simpa [show (5 ^ 2 : ℕ) = 25 by norm_num] using
    card_zeroComponent_poeAddGraph_zmod_prime_pow (n := 2) Nat.prime_five (by omega)

/-- The component of `6` in `poeAddGraph (ZMod 25)` has `10` vertices. -/
theorem card_sixComponent_poeAddGraph_zmod_25 :
    Nat.card ((poeAddGraph (ZMod 25)).connectedComponentMk 6) = 10 :=
  card_higherComponent_zmod_25 addOrderOf_six_zmod_25

/-- The component of `2` in `poeAddGraph (ZMod 25)` has `10` vertices. -/
theorem card_twoComponent_poeAddGraph_zmod_25 :
    Nat.card ((poeAddGraph (ZMod 25)).connectedComponentMk 2) = 10 :=
  card_higherComponent_zmod_25 addOrderOf_two_zmod_25

open scoped Papers.arxiv_2603_19669 in
/-- The vertex `6` in `poeAddGraph (ZMod 25)` has degree `4`. -/
theorem degree_six_poeAddGraph_zmod_25 :
    (poeAddGraph (ZMod 25)).degree 6 = 4 := by
  have h6 : addOrderOf (6 : ZMod (5 ^ 2)) = 5 ^ 2 := by
    simpa [show (5 ^ 2 : ℕ) = 25 by norm_num] using addOrderOf_six_zmod_25
  simpa [show (5 ^ 2 : ℕ) = 25 by norm_num] using
    poeAddGraph_zmod_prime_pow_degree_of_pow (p := 5) (n := 2) (k := 2)
      Nat.prime_five (by omega) le_rfl h6

/-- Explicit separation and adjacency witnesses on `poeAddGraph (ZMod 25)`: components `0`, `6`,
and `2` are pairwise distinct, `6 ~ 4`, and `¬ (6 ~ 19)`. -/
theorem poeAddGraph_zmod_25_witnesses :
    (poeAddGraph (ZMod 25)).connectedComponentMk 0 ≠
      (poeAddGraph (ZMod 25)).connectedComponentMk 6 ∧
    (poeAddGraph (ZMod 25)).connectedComponentMk 0 ≠
      (poeAddGraph (ZMod 25)).connectedComponentMk 2 ∧
    (poeAddGraph (ZMod 25)).connectedComponentMk 6 ≠
      (poeAddGraph (ZMod 25)).connectedComponentMk 2 ∧
    (poeAddGraph (ZMod 25)).Adj 6 4 ∧
    ¬ (poeAddGraph (ZMod 25)).Adj 6 19 := by
  let φ := ZMod.castHom (show 5 ∣ 25 by norm_num) (ZMod 5)
  have h5_25 : ∀ u v : ZMod 25, (poeAddGraph (ZMod 25)).Adj u v → φ u + φ v = 0 := fun u v h ↦ by
    have hp : 5 • (u + v) = 0 := five_nsmul_add_eq_zero_of_adj_zmod_25 h
    have h25 : 25 ∣ 5 * (u + v).val := (ZMod.natCast_eq_zero_iff _ 25).mp (by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]; exact hp)
    have hdvd : 5 ∣ (u + v).val := (Nat.mul_dvd_mul_iff_left (by omega : 0 < 5)).mp
      (by simpa [show (25 : ℕ) = 5 * 5 by norm_num] using h25)
    simpa [map_add] using (show φ (u + v) = 0 by
      rw [← ZMod.natCast_zmod_val (u + v), map_natCast, ZMod.natCast_eq_zero_iff]; exact hdvd)
  have hpm : ∀ {u v : ZMod 25}, (poeAddGraph (ZMod 25)).Reachable u v →
      φ v = φ u ∨ φ v = -φ u := by
    intro u v ⟨w⟩
    induction w with
    | nil => exact Or.inl rfl
    | @cons a b _ hadj _ ih =>
      have hba := eq_neg_of_add_eq_zero_right (h5_25 a b hadj)
      rcases ih with ih | ih
      · exact Or.inr (ih.trans hba)
      · exact Or.inl (by rw [ih, hba, neg_neg])
  have hsep : ∀ u v : ZMod 25, φ v ≠ φ u → φ v ≠ -φ u →
      (poeAddGraph (ZMod 25)).connectedComponentMk u ≠
        (poeAddGraph (ZMod 25)).connectedComponentMk v :=
    fun u v h1 h2 h ↦ (hpm (ConnectedComponent.exact h)).elim h1 h2
  refine ⟨hsep _ _ (by decide) (by decide), hsep _ _ (by decide) (by decide),
    hsep _ _ (by decide) (by decide), ?_, ?_⟩
  · rw [poeAddGraph_adj]; refine ⟨by decide, ?_⟩
    rw [show (6 : ZMod 25) + 4 = ((10 : ℕ) : ZMod 25) by decide,
      ZMod.addOrderOf_coe _ (by norm_num)]; norm_num [Nat.prime_five]
  · intro h; rw [poeAddGraph_adj, show (6 : ZMod 25) + 19 = 0 by decide, addOrderOf_zero] at h
    exact Nat.not_prime_one h.2

end ZMod25Witness

end Papers.arxiv_2603_19669
