module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19934.UnprovabilityKORecStages
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `DTIME[n^{3k+2}]/n^{2/3}` Circuit Reconstruction Certificate (`pvReconstructEval`)

This module completes the `DTIME[(n + 1)^{3k+2}]` with `⌊n^{2/3}⌋` advice certificate for
`reconstructEval` (`pvReconstructEval`, `isInDTIMEAdvice_pvReconstructEval`) by combining the
parameter decoding stage (`reconstructEval_stageA`) with the outer-loop, output, and evaluation
stages proved in `UnprovabilityKORecStages` (`unprovability.tex:36-48`).
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.MultiTapeTM
open FirstOrder FirstOrder.Language

private theorem reconstructEval_stageA {c₁ c₂ k es2 eW eLog A M2 Kq : ℕ}
    (hk : 1 ≤ k) (hA1 : 1 ≤ A) (heLog : 1 ≤ eLog)
    (hM2_eq : M2 = (c₂ + 2) ^ 2 * 2 ^ (2 * k) * A) (hM2_ge_A : A ≤ M2) (hKq_eq : Kq = 64 * M2)
    (hes2_le : es2 ≤ eLog) (heW_le : eW ≤ eLog)
    (hpow_le_eLog : ∀ q N : ℕ, q ≤ eLog → ((encNat N).length + 1) ^ q ≤ 2 * A * (N + 1))
    (hes2 : ComputableInO (fun m : ℕ => c₂ * m ^ k) encNat encNat
      (fun a => ((encNat a).length + 1) ^ es2) (fun a => ((encNat a).length + 1) ^ es2))
    (heW : ComputableInO (fun m : ℕ => (m + c₂ * m ^ k).size) encNat encNat
      (fun a => ((encNat a).length + 1) ^ eW) (fun a => ((encNat a).length + 1) ^ eW))
    (hpar_bounds : ∀ p : List Bool × List Bool,
      let n := p.1.length; let N := p.1.length + p.2.length
      let m := ceilRoot (2 * k) n; let s₂ := c₂ * m ^ k; let W := (m + s₂).size
      ((encQueryPar (parOfRec c₂ k p)).length ≤ Kq * (N + 1) ^ 2) ∧
      ((8 * W + 33) ^ eLog ≤ 2 * A * (N + 1)) ∧
      (s₂ ≤ c₂ * 2 ^ (2 * k) * (N + 1)) ∧
      ((s₂ + 1) * (N + s₂ + W + 1) ≤ Kq * (N + 1) ^ 2)) :
    let Ksetup := 64 * (Kq ^ 3 + c₁ + c₂ + 4)
    ComputableInO (parOfRec c₂ k) (encPair encBits encBits) encQueryPar
      (fun p => Ksetup * (p.1.length + p.2.length + 1) ^ 3)
      (fun p => Ksetup * (p.1.length + p.2.length + 1) ^ 3) := by
  intro Ksetup
  have hx := ComputableInO.fst encBits encBits
  have ha := ComputableInO.snd encBits encBits
  have hnB := ComputableInO.lengthNat.comp_linear hx
  have hmU := (computableInO_ceilRoot_unary (r := 2 * k) (by omega)).comp' hx
  have hrU := (computableInO_floorRoot_unary (r := 3 * k) (by omega)).comp' hx
  have hmB := ComputableInO.unaryToNat.comp' hmU
  have hs2B := hes2.comp' hmB
  have hs2U := ComputableInO.natToUnary.comp' hs2B
  have hWB := heW.comp' hmB
  have hWU := ComputableInO.natToUnary.comp' hWB
  have hi := computableInO_decodeNatBits.comp'
    (computableInO_takeBits' (ComputableInO.unframe' ha) hmU)
  have hdCode := ComputableInO.dropFrame' (ComputableInO.unframe' (ComputableInO.dropFrame' ha))
  have hdGates := computableInO_decodeGatesCapped.comp'
    ((hs2U.prod hWU).prod (ComputableInO.unframe' hdCode))
  have hdOut := computableInO_decodeNatBits.comp'
    (computableInO_takeBits' (ComputableInO.unframe' (ComputableInO.dropFrame' hdCode)) hWU)
  have hpar_raw := (hmU.prod hrU).prod ((hi.prod hnB).prod (hdGates.prod hdOut))
  refine (hpar_raw.of_enc_eq fun _ => rfl).mono 64 (fun p => ?_) (fun p => ?_)
  all_goals
  · dsimp only [Function.comp_apply]
    set n := p.1.length; set N := p.1.length + p.2.length
    set m := ceilRoot (2 * k) n; set r := floorRoot (3 * k) n
    set s₂ := c₂ * m ^ k; set W := (m + s₂).size
    obtain ⟨hparLen, hW_pow, hs2_le, hdecG⟩ := hpar_bounds p
    have hN1 := Nat.succ_pos N
    have hm_le : m ≤ n := ceilRoot_le (by omega)
    have hr_le : r ≤ n := floorRoot_le (3 * k) n
    have hN1_sq : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (by decide) _
    have hN1_23 : (N + 1) ^ 2 ≤ (N + 1) ^ 3 := Nat.pow_le_pow_right hN1 (by decide)
    have hN1_13 : N + 1 ≤ (N + 1) ^ 3 := hN1_sq.trans hN1_23
    have hn_sq : (n + 1) ^ 2 ≤ (N + 1) ^ 3 :=
      (Nat.pow_le_pow_left (by omega) 2).trans hN1_23
    have hlen_m : (encNat m).length ≤ (encNat N).length := by
      simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (by omega)
    have hes2_bnd : ((encNat m).length + 1) ^ es2 ≤ 2 * A * (N + 1) :=
      (Nat.pow_le_pow_left (by omega) es2).trans (hpow_le_eLog es2 N hes2_le)
    have heW_bnd : ((encNat m).length + 1) ^ eW ≤ 2 * A * (N + 1) :=
      (Nat.pow_le_pow_left (by omega) eW).trans (hpow_le_eLog eW N heW_le)
    have hW_lin : W ≤ 2 * A * (N + 1) :=
      (by omega : W ≤ 8 * W + 33).trans ((Nat.le_self_pow (by omega) _).trans hW_pow)
    have hs2_M2 : s₂ ≤ M2 * (N + 1) := by
      have h1 : c₂ * 2 ^ (2 * k) ≤ M2 := by
        have hc2_le : c₂ ≤ (c₂ + 2) ^ 2 := (by omega : c₂ ≤ c₂ + 2).trans
          (Nat.le_self_pow (by decide) _)
        rw [hM2_eq]
        exact (Nat.mul_le_mul_right _ hc2_le).trans (Nat.le_mul_of_pos_right _ hA1)
      exact hs2_le.trans (Nat.mul_le_mul_right (N + 1) h1)
    have hA_M2 : A * (N + 1) ≤ M2 * (N + 1) ^ 2 := Nat.mul_le_mul hM2_ge_A hN1_sq
    have hM2_sq : M2 * (N + 1) ≤ M2 * (N + 1) ^ 2 := Nat.mul_le_mul_left M2 hN1_sq
    have huf_le : (unframe p.2).length ≤ p.2.length := length_unframe_le p.2
    have hdf_le : (dropFrame p.2).length ≤ p.2.length := length_dropFrame_le p.2
    have hdC_le : (dropFrame (unframe (dropFrame p.2))).length ≤ p.2.length :=
      (length_dropFrame_le _).trans ((length_unframe_le _).trans hdf_le)
    have hdG_in_le : (unframe (dropFrame (unframe (dropFrame p.2)))).length ≤ p.2.length :=
      (length_unframe_le _).trans hdC_le
    have hdO_in_le :
        (unframe (dropFrame (dropFrame (unframe (dropFrame p.2))))).length ≤ p.2.length :=
      (length_unframe_le _).trans ((length_dropFrame_le _).trans hdC_le)
    have hdecG_sp : (s₂ + 1) * (W + 1) +
        (unframe (dropFrame (unframe (dropFrame p.2)))).length + 1 ≤
        Kq * (N + 1) ^ 2 + 1 := by
      have h1 : (s₂ + 1) * (W + 1) + (unframe (dropFrame (unframe (dropFrame p.2)))).length + 1 ≤
          (s₂ + 1) * (N + s₂ + W + 1) + 1 := by
        have hp2N : p.2.length ≤ N := Nat.le_add_left _ _
        have hpos : 0 < s₂ + 1 := by omega
        have := Nat.le_mul_of_pos_left (N + s₂) hpos
        have hmul : (s₂ + 1) * (N + s₂ + W + 1) = (s₂ + 1) * (N + s₂) + (s₂ + 1) * (W + 1) := by
          ring
        omega
      exact h1.trans (Nat.add_le_add_right hdecG 1)
    have hdecG_tm : (s₂ + W +
        (unframe (dropFrame (unframe (dropFrame p.2)))).length + 1) ^ 3 ≤
        Kq ^ 3 * (N + 1) ^ 3 := by
      have hbase : s₂ + W + (unframe (dropFrame (unframe (dropFrame p.2)))).length + 1 ≤
          Kq * (N + 1) := by
        have hM2_pos : 1 ≤ M2 := le_trans hA1 hM2_ge_A
        have h64 : Kq * (N + 1) = 64 * (M2 * (N + 1)) := by rw [hKq_eq]; ring
        have hN_M2 : N + 1 ≤ M2 * (N + 1) := Nat.le_mul_of_pos_left _ hM2_pos
        have hW_M2 : W ≤ 2 * (M2 * (N + 1)) := by
          have := Nat.mul_le_mul_right (N + 1) (Nat.mul_le_mul_left 2 hM2_ge_A)
          linarith
        omega
      calc _ ≤ (Kq * (N + 1)) ^ 3 := Nat.pow_le_pow_left hbase 3
        _ = Kq ^ 3 * (N + 1) ^ 3 := mul_pow Kq (N + 1) 3
    have htake_i : ((unframe p.2).take m).length ≤ m := List.length_take_le _ _
    have htake_o :
        ((unframe (dropFrame (dropFrame (unframe (dropFrame p.2))))).take W).length ≤ W :=
      List.length_take_le _ _
    have htake_i_sq : (((unframe p.2).take m).length + 1) ^ 2 ≤ (N + 1) ^ 3 :=
      (Nat.pow_le_pow_left (by omega) 2).trans hN1_23
    have htake_o_sq : (((unframe (dropFrame (dropFrame (unframe (dropFrame p.2))))).take W).length +
        1) ^ 2 ≤ Kq ^ 3 * (N + 1) ^ 3 := by
      have h1 : ((unframe (dropFrame (dropFrame (unframe (dropFrame p.2))))).take W).length + 1 ≤
          Kq * (N + 1) := by
        have hM2_pos : 1 ≤ M2 := le_trans hA1 hM2_ge_A
        have h64 : Kq * (N + 1) = 64 * (M2 * (N + 1)) := by rw [hKq_eq]; ring
        have hW_M2 : W ≤ 2 * (M2 * (N + 1)) := by
          have := Nat.mul_le_mul_right (N + 1) (Nat.mul_le_mul_left 2 hM2_ge_A)
          linarith
        have hN_M2 : N + 1 ≤ M2 * (N + 1) := Nat.le_mul_of_pos_left _ hM2_pos
        omega
      calc _ ≤ (Kq * (N + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = Kq ^ 2 * (N + 1) ^ 2 := mul_pow Kq (N + 1) 2
        _ ≤ Kq ^ 3 * (N + 1) ^ 3 := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by decide))
            hN1_23
    have hlen_n : (encNat n).length ≤ n := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
    have hlen_s2 : (encNat s₂).length ≤ s₂ := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
    have hlen_W : (encNat W).length ≤ W := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
    have hlen_i : (encNat (decodeNatBits ((unframe p.2).take m))).length ≤ m :=
      (length_encNat_decodeNatBits_le _).trans htake_i
    have hlen_o : (encNat (decodeNatBits
        ((unframe (dropFrame (dropFrame (unframe (dropFrame p.2))))).take W))).length ≤ W :=
      (length_encNat_decodeNatBits_le _).trans htake_o
    have hlen_dG : (encList encGate
        (decodeGatesCapped s₂ W (unframe (dropFrame (unframe (dropFrame p.2)))))).length ≤
        Kq * (N + 1) ^ 2 := by
      have hparLen' : (encQueryPar (parOfRec c₂ k p)).length ≤ Kq * (N + 1) ^ 2 := hparLen
      have h1 : (parOfRec c₂ k p).1.1 = m := rfl; have h2 : (parOfRec c₂ k p).1.2 = r := rfl
      have h3 : (parOfRec c₂ k p).2.1.2 = n := rfl
      have h4 : (parOfRec c₂ k p).2.2.1 =
          decodeGatesCapped s₂ W (unframe (dropFrame (unframe (dropFrame p.2)))) := rfl
      have heq : (encQueryPar (parOfRec c₂ k p)).length =
          2 * (2 * m + 1 + r) + 1 +
          (2 * (2 * (encNat (parOfRec c₂ k p).2.1.1).length + 1 + (encNat n).length) + 1 +
          (2 * (encList encGate (parOfRec c₂ k p).2.2.1).length + 1 +
            (encNat (parOfRec c₂ k p).2.2.2).length)) :=
        length_encQueryPar (parOfRec c₂ k p)
      rw [h4] at heq
      omega
    have hKq_pos : 1 ≤ Kq := by rw [hKq_eq]; have := le_trans hA1 hM2_ge_A; omega
    have hKq_le_3 : Kq ≤ Kq ^ 3 := Nat.le_self_pow (by decide) Kq
    have hKq2_3 : Kq * (N + 1) ^ 2 ≤ Kq ^ 3 * (N + 1) ^ 3 := Nat.mul_le_mul hKq_le_3 hN1_23
    have h1_le_Kq3 : (N + 1) ^ 3 ≤ Kq ^ 3 * (N + 1) ^ 3 :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos hKq_pos)
    have hK_ge : 64 * (Kq ^ 3 * (N + 1) ^ 3) + 256 * (N + 1) ^ 3 ≤ Ksetup * (N + 1) ^ 3 := by
      have hK_eq : Ksetup * (N + 1) ^ 3 =
          64 * (Kq ^ 3 * (N + 1) ^ 3) + 64 * (c₁ * (N + 1) ^ 3) + 64 * (c₂ * (N + 1) ^ 3) +
          256 * (N + 1) ^ 3 := by simp only [Ksetup]; ring
      omega
    have hKq_eq' : Kq * (N + 1) ^ 2 = 64 * (M2 * (N + 1) ^ 2) := by rw [hKq_eq]; ring
    have hM2_le_Kq3 : M2 * (N + 1) ^ 2 ≤ Kq ^ 3 * (N + 1) ^ 3 := by omega
    have h2A_le_Kq3 : 2 * A * (N + 1) ≤ 2 * (Kq ^ 3 * (N + 1) ^ 3) := by
      linarith [hA_M2, hM2_le_Kq3]
    have hn_le_N : n ≤ N := Nat.le_add_right _ _
    have hp2_le_N : p.2.length ≤ N := Nat.le_add_left _ _
    have hlen_in : (encPair encBits encBits p).length = 2 * n + 1 + p.2.length := length_encPair p
    simp only [hlen_in]
    omega

private theorem reconstructEval_outerRound {c₁ c₂ k e eg eLog A Kq Kstep : ℕ}
    (hk : 1 ≤ k) (heg_le : eg ≤ e) (heLog : 2 ≤ eLog)
    (hKstep : Kstep = (c₁ + 2) * (2 * Kq + c₁ + 2 * A + 4) + 2 * c₁ * A + 4 * A + 8)
    (p : List Bool × List Bool) (i : ℕ) (hi : i < c₁ * p.1.length ^ k)
    (hQ_le :
      let par := parOfRec c₂ k p; let V := p.1.length + c₁ * p.1.length ^ k
      let gMax := listMax (fun g => (encGate g).length) par.2.2.1
      let inpB := par.1.1 + par.1.2 + (encNat par.2.1.1).length + (encNat par.2.1.2).length +
        (encNat V).length + (encNat V).length + 4
      (par.2.2.1.length + 1) *
        (inpB + par.2.2.1.length + (gMax + 1) ^ e + (encList encGate par.2.2.1).length) +
        ((encNat par.2.2.2).length + 1) ^ e ≤ Kq * (p.1.length + p.2.length + 1) ^ 2)
    (hparLen : (encQueryPar (parOfRec c₂ k p)).length ≤ Kq * (p.1.length + p.2.length + 1) ^ 2)
    (hV_pow : (8 * (encNat (p.1.length + c₁ * p.1.length ^ k)).length + 33) ^ eLog ≤
      2 * A * (p.1.length + p.2.length + 1))
    (hgs_state : (encList encGate ((List.range i).map fun j =>
      reconstructGate (parOfRec c₂ k p) (p.1.length + c₁ * p.1.length ^ k) (p.1.length + j))).length
      ≤ 2 * c₁ * A * (p.1.length + p.2.length + 1) ^ (k + 1)) :
    let N := p.1.length + p.2.length
    let par := parOfRec c₂ k p; let V := p.1.length + c₁ * p.1.length ^ k
    let v := par.2.1.2 + i
    let gs := (List.range i).map fun j => reconstructGate par V (par.2.1.2 + j)
    (V + 1) * (outerGateQ eg par V v + V + (encQueryPar par).length + (encNat v).length + 1) +
      (encList encGate gs).length + ((encNat i).length + 1) ^ 2 +
      ((encNat par.2.1.2).length + 1) ^ 2 + 1 ≤ Kstep * (N + 1) ^ (2 * k + 1) := by
  set n := p.1.length; set N := p.1.length + p.2.length
  set par := parOfRec c₂ k p; set V := n + c₁ * n ^ k; set v := n + i
  have hpar_n : par.2.1.2 = n := rfl
  have hparLen' : (encQueryPar par).length ≤ Kq * (N + 1) ^ 2 := hparLen
  have hV_lin : 8 * (encNat V).length + 33 ≤ 2 * A * (N + 1) :=
    (Nat.le_self_pow (by omega) _).trans hV_pow
  have hv_le_V : (encNat v).length ≤ (encNat V).length := by
    simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (by omega)
  have hi_le_V : (encNat i).length ≤ (encNat V).length := by
    simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (by omega)
  have hn_le_V : (encNat n).length ≤ (encNat V).length := by
    simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (by omega)
  have hQ_step : outerGateQ eg par V v ≤ Kq * (N + 1) ^ 2 :=
    le_trans (outerGateQ_mono heg_le hv_le_V) hQ_le
  have hV_bnd : V + 1 ≤ (c₁ + 2) * (N + 1) ^ k := by
    have hnk : n ^ k ≤ (N + 1) ^ k := Nat.pow_le_pow_left (by omega) k
    have hn1 : n + 1 ≤ (N + 1) ^ k :=
      (by omega : n + 1 ≤ N + 1).trans (Nat.le_self_pow (by omega) _)
    have hcnk : c₁ * n ^ k ≤ c₁ * (N + 1) ^ k := Nat.mul_le_mul_left c₁ hnk
    have hexp : (c₁ + 2) * (N + 1) ^ k = c₁ * (N + 1) ^ k + 2 * (N + 1) ^ k := by ring
    omega
  have hpow2 : (N + 1) ^ 2 ≤ (N + 1) ^ (k + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos N) (by omega)
  have hpowk : (N + 1) ^ k ≤ (N + 1) ^ (k + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos N) (by omega)
  have hpow1 : N + 1 ≤ (N + 1) ^ (k + 1) := Nat.le_self_pow (by omega) (N + 1)
  have hpow_k1 : (N + 1) ^ (k + 1) ≤ (N + 1) ^ (2 * k + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos N) (by omega)
  have hpow_1_2k1 : N + 1 ≤ (N + 1) ^ (2 * k + 1) := hpow1.trans hpow_k1
  have hinner_le : outerGateQ eg par V v + V + (encQueryPar par).length +
      (encNat v).length + 1 ≤ (2 * Kq + c₁ + 2 * A + 4) * (N + 1) ^ (k + 1) := by
    have h1 : Kq * (N + 1) ^ 2 ≤ Kq * (N + 1) ^ (k + 1) := Nat.mul_le_mul_left Kq hpow2
    have h2 : (c₁ + 2) * (N + 1) ^ k ≤ (c₁ + 2) * (N + 1) ^ (k + 1) :=
      Nat.mul_le_mul_left _ hpowk
    have h3 : 2 * A * (N + 1) ≤ 2 * A * (N + 1) ^ (k + 1) := Nat.mul_le_mul_left _ hpow1
    have h4 : 1 ≤ (N + 1) ^ (k + 1) := Nat.one_le_pow _ _ (Nat.succ_pos N)
    have hexp : (2 * Kq + c₁ + 2 * A + 4) * (N + 1) ^ (k + 1) =
        Kq * (N + 1) ^ (k + 1) + Kq * (N + 1) ^ (k + 1) +
        (c₁ + 2) * (N + 1) ^ (k + 1) + 2 * A * (N + 1) ^ (k + 1) + 2 * (N + 1) ^ (k + 1) := by
      ring
    omega
  have hprod_le : (V + 1) * (outerGateQ eg par V v + V + (encQueryPar par).length +
      (encNat v).length + 1) ≤
      (c₁ + 2) * (2 * Kq + c₁ + 2 * A + 4) * (N + 1) ^ (2 * k + 1) := by
    calc _ ≤ ((c₁ + 2) * (N + 1) ^ k) * ((2 * Kq + c₁ + 2 * A + 4) * (N + 1) ^ (k + 1)) :=
          Nat.mul_le_mul hV_bnd hinner_le
      _ = (c₁ + 2) * (2 * Kq + c₁ + 2 * A + 4) * ((N + 1) ^ k * (N + 1) ^ (k + 1)) := by ring
      _ = (c₁ + 2) * (2 * Kq + c₁ + 2 * A + 4) * (N + 1) ^ (2 * k + 1) := by
          rw [← pow_add, show k + (k + 1) = 2 * k + 1 by ring]
  have hgs_le : (encList encGate
      ((List.range i).map fun j => reconstructGate par V (n + j))).length ≤
      2 * c₁ * A * (N + 1) ^ (2 * k + 1) :=
    hgs_state.trans (Nat.mul_le_mul_left _ hpow_k1)
  have hsq_i : ((encNat i).length + 1) ^ 2 ≤ 2 * A * (N + 1) ^ (2 * k + 1) := by
    have h1 : ((encNat i).length + 1) ^ 2 ≤ (8 * (encNat V).length + 33) ^ eLog :=
      (Nat.pow_le_pow_left (by omega) 2).trans
        (Nat.pow_le_pow_right (by omega) heLog)
    exact (h1.trans hV_pow).trans (Nat.mul_le_mul_left (2 * A) hpow_1_2k1)
  have hsq_n : ((encNat n).length + 1) ^ 2 ≤ 2 * A * (N + 1) ^ (2 * k + 1) := by
    have h1 : ((encNat n).length + 1) ^ 2 ≤ (8 * (encNat V).length + 33) ^ eLog :=
      (Nat.pow_le_pow_left (by omega) 2).trans
        (Nat.pow_le_pow_right (by omega) heLog)
    exact (h1.trans hV_pow).trans (Nat.mul_le_mul_left (2 * A) hpow_1_2k1)
  have hexp : Kstep * (N + 1) ^ (2 * k + 1) =
      (c₁ + 2) * (2 * Kq + c₁ + 2 * A + 4) * (N + 1) ^ (2 * k + 1) +
      2 * c₁ * A * (N + 1) ^ (2 * k + 1) + 2 * A * (N + 1) ^ (2 * k + 1) +
      2 * A * (N + 1) ^ (2 * k + 1) + 8 * (N + 1) ^ (2 * k + 1) := by
    rw [hKstep]; ring
  have h1_2k1 : 1 ≤ (N + 1) ^ (2 * k + 1) := Nat.one_le_pow _ _ (Nat.succ_pos N)
  change (V + 1) * (outerGateQ eg par V (par.2.1.2 + i) + V + (encQueryPar par).length +
      (encNat (par.2.1.2 + i)).length + 1) +
    (encList encGate ((List.range i).map fun j => reconstructGate par V (par.2.1.2 + j))).length +
    ((encNat i).length + 1) ^ 2 + ((encNat par.2.1.2).length + 1) ^ 2 + 1 ≤
    Kstep * (N + 1) ^ (2 * k + 1)
  rw [hpar_n]
  change (V + 1) * (outerGateQ eg par V v + V + (encQueryPar par).length +
      (encNat v).length + 1) +
    (encList encGate ((List.range i).map fun j => reconstructGate par V (n + j))).length +
    ((encNat i).length + 1) ^ 2 + ((encNat n).length + 1) ^ 2 + 1 ≤
    Kstep * (N + 1) ^ (2 * k + 1)
  omega

private theorem reconstructEval_stageSetup {c₁ k es1 eV eLog A : ℕ}
    (hk : 1 ≤ k) (hes1_le : es1 ≤ eLog) (heV_le : eV ≤ eLog)
    (hpow_le_eLog : ∀ (q N : ℕ), q ≤ eLog → ((encNat N).length + 1) ^ q ≤ 2 * A * (N + 1))
    (hes1 : ComputableInO (fun n : ℕ => c₁ * n ^ k) encNat encNat
      (fun n => ((encNat n).length + 1) ^ es1) (fun n => ((encNat n).length + 1) ^ es1))
    (heV : ComputableInO (fun n : ℕ => n + c₁ * n ^ k) encNat encNat
      (fun n => ((encNat n).length + 1) ^ eV) (fun n => ((encNat n).length + 1) ^ eV)) :
    ComputableInO
      (fun p : List Bool × List Bool => List.replicate (c₁ * p.1.length ^ k) true)
      (encPair encBits encBits) encBits
      (fun p => (c₁ + 2 * A + 2) * (p.1.length + p.2.length + 1) ^ k)
      (fun p => (c₁ + 2 * A + 2) * (p.1.length + p.2.length + 1) ^ k) ∧
    ComputableInO
      (fun p : List Bool × List Bool => p.1.length + c₁ * p.1.length ^ k)
      (encPair encBits encBits) encNat
      (fun p => (2 * A + 2) * (p.1.length + p.2.length + 1))
      (fun p => (2 * A + 2) * (p.1.length + p.2.length + 1)) := by
  have hx := ComputableInO.fst encBits encBits
  have hnB := ComputableInO.lengthNat.comp_linear hx
  have hs1U := ComputableInO.natToUnary.comp' (hes1.comp' hnB)
  have hVB_raw := heV.comp' hnB
  refine ⟨?_, ?_⟩
  · have hraw : ComputableInO
        (fun p : List Bool × List Bool => List.replicate (c₁ * p.1.length ^ k) true)
        (encPair encBits encBits) encBits _ _ :=
      ((ComputableInO.id' (encMid := encUnary)).of_enc_eq
        (g := fun n : ℕ => List.replicate n true) fun _ => rfl).comp_linear hs1U
    refine hraw.mono 16 (fun p => ?_) (fun p => ?_)
    all_goals
    · dsimp only [Function.comp_apply]
      set n := p.1.length; set N := p.1.length + p.2.length
      have hnk : n ^ k ≤ (N + 1) ^ k := Nat.pow_le_pow_left (by omega) k
      have hN1k : N + 1 ≤ (N + 1) ^ k := Nat.le_self_pow (by omega) _
      have hes1_bnd : ((encNat n).length + 1) ^ es1 ≤ 2 * A * (N + 1) := by
        have h1 : (encNat n).length ≤ (encNat N).length := by
          simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (by omega)
        exact (Nat.pow_le_pow_left (by omega) es1).trans (hpow_le_eLog es1 N hes1_le)
      have hcs1 : c₁ * n ^ k ≤ c₁ * (N + 1) ^ k := Nat.mul_le_mul_left c₁ hnk
      have h2A : 2 * A * (N + 1) ≤ 2 * A * (N + 1) ^ k := Nat.mul_le_mul_left _ hN1k
      have hmul : (c₁ + 2 * A + 2) * (N + 1) ^ k =
          c₁ * (N + 1) ^ k + 2 * A * (N + 1) ^ k + 2 * (N + 1) ^ k := by ring
      simp only [length_encPair, encBits_apply]
      omega
  · refine (hVB_raw.of_enc_eq fun _ => rfl).mono 16 (fun p => ?_) (fun p => ?_)
    all_goals
    · dsimp only [Function.comp_apply]
      set n := p.1.length; set N := p.1.length + p.2.length
      have heV_bnd : ((encNat n).length + 1) ^ eV ≤ 2 * A * (N + 1) := by
        have h1 : (encNat n).length ≤ (encNat N).length := by
          simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (by omega)
        exact (Nat.pow_le_pow_left (by omega) eV).trans (hpow_le_eLog eV N heV_le)
      have hmul : (2 * A + 2) * (N + 1) = 2 * A * (N + 1) + 2 * (N + 1) := by ring
      simp only [length_encPair, encBits_apply]
      omega

private theorem reconstructEval_assemble
    {c₁ c₂ k e eg e7 ee eLog A Kq Ksetup Kstep KB : ℕ}
    (hc₁ : 1 ≤ c₁) (hk : 1 ≤ k)
    (heg_le : eg ≤ e) (he7_le : e7 ≤ e) (hee : 1 ≤ ee) (hee_le : ee ≤ eLog)
    (heLog2 : 2 ≤ eLog) (hA1 : 1 ≤ A)
    (hKstep : Kstep = (c₁ + 2) * (2 * Kq + c₁ + 2 * A + 4) + 2 * c₁ * A + 4 * A + 8)
    (hKB : KB = (2 * c₁ + 4) * A + 4)
    (hgate : ComputableInO (fun q : (QueryPar × ℕ) × ℕ => reconstructGate q.1.1 q.1.2 q.2)
      (encPair (encPair encQueryPar encNat) encNat) encGate
      (fun q => (q.1.2 + 1) * (outerGateQ eg q.1.1 q.1.2 q.2 + q.1.2 +
        (encQueryPar q.1.1).length + (encNat q.2).length + 1))
      (fun q => outerGateQ eg q.1.1 q.1.2 q.2 + q.1.2 +
        (encQueryPar q.1.1).length + (encNat q.2).length + 1))
    (hg7 : ComputableInO (fun q : (QueryPar × ℕ) × ℕ => reconstructGate2 q.1.1 q.1.2 q.2 7)
      (encPair (encPair encQueryPar encNat) encNat) (encPair encNat encNat)
      (fun q => (q.1.2 + 1) * (outerGateQ e7 q.1.1 q.1.2 q.2 + q.1.2 +
        (encQueryPar q.1.1).length + (encNat q.2).length + 1))
      (fun q => outerGateQ e7 q.1.1 q.1.2 q.2 + q.1.2 +
        (encQueryPar q.1.1).length + (encNat q.2).length + 1))
    (heval : ComputableInO
      (fun p : (List Bool × List (Op × List ℕ)) × ℕ => Boolean.evalOutput p.1.1 p.1.2 p.2)
      (encPair (encPair encBits (encList encGate)) encNat) encBool
      (fun p => (p.1.2.length + 1) * (p.1.1.length + p.1.2.length +
        (listMax (fun g => (encGate g).length) p.1.2 + 1) ^ ee +
        (encList encGate p.1.2).length) + ((encNat p.2).length + 1) ^ ee)
      (fun p => p.1.1.length + p.1.2.length +
        (listMax (fun g => (encGate g).length) p.1.2 + 1) ^ ee +
        (encList encGate p.1.2).length + ((encNat p.2).length + 1) ^ ee))
    (hpar : ComputableInO (parOfRec c₂ k) (encPair encBits encBits) encQueryPar
      (fun p => Ksetup * (p.1.length + p.2.length + 1) ^ 3)
      (fun p => Ksetup * (p.1.length + p.2.length + 1) ^ 3))
    (hs1List : ComputableInO
      (fun p : List Bool × List Bool => List.replicate (c₁ * p.1.length ^ k) true)
      (encPair encBits encBits) encBits
      (fun p => (c₁ + 2 * A + 2) * (p.1.length + p.2.length + 1) ^ k)
      (fun p => (c₁ + 2 * A + 2) * (p.1.length + p.2.length + 1) ^ k))
    (hVB : ComputableInO
      (fun p : List Bool × List Bool => p.1.length + c₁ * p.1.length ^ k)
      (encPair encBits encBits) encNat
      (fun p => (2 * A + 2) * (p.1.length + p.2.length + 1))
      (fun p => (2 * A + 2) * (p.1.length + p.2.length + 1)))
    (hQ_le : ∀ p : List Bool × List Bool,
      let par := parOfRec c₂ k p; let V := p.1.length + c₁ * p.1.length ^ k
      let gMax := listMax (fun g => (encGate g).length) par.2.2.1
      let inpB := par.1.1 + par.1.2 + (encNat par.2.1.1).length + (encNat par.2.1.2).length +
        (encNat V).length + (encNat V).length + 4
      (par.2.2.1.length + 1) *
        (inpB + par.2.2.1.length + (gMax + 1) ^ e + (encList encGate par.2.2.1).length) +
        ((encNat par.2.2.2).length + 1) ^ e ≤ Kq * (p.1.length + p.2.length + 1) ^ 2)
    (hparLen : ∀ p : List Bool × List Bool,
      (encQueryPar (parOfRec c₂ k p)).length ≤ Kq * (p.1.length + p.2.length + 1) ^ 2)
    (hV_pow : ∀ p : List Bool × List Bool,
      (8 * (encNat (p.1.length + c₁ * p.1.length ^ k)).length + 33) ^ eLog ≤
        2 * A * (p.1.length + p.2.length + 1)) :
    ∃ C : ℕ,
      ComputableInO (fun p : List Bool × List Bool => reconstructEval c₁ c₂ k p.1 p.2)
        (encPair encBits encBits) encBool
        (fun p => C * (p.1.length + p.2.length + 1) ^ (3 * k + 2))
        (fun p => C * (p.1.length + p.2.length + 1) ^ (3 * k + 2)) := by
  let encOuterP := encPair encQueryPar encNat
  let encOuterB := encPair encNat (encList encGate)
  have houterStep := reconstructEval_outerStep hgate
  have houter_state : ∀ (p : List Bool × List Bool) (i : ℕ), i ≤ c₁ * p.1.length ^ k →
      let N := p.1.length + p.2.length
      let V := p.1.length + c₁ * p.1.length ^ k
      let gs := (List.range i).map fun j => reconstructGate (parOfRec c₂ k p) V (p.1.length + j)
      (encList encGate gs).length ≤ 2 * c₁ * A * (N + 1) ^ (k + 1) := by
    intro p i hi
    set n := p.1.length; set N := p.1.length + p.2.length; set V := n + c₁ * n ^ k
    have hV_lin : 8 * (encNat V).length + 33 ≤ 2 * A * (N + 1) :=
      (Nat.le_self_pow (by omega) _).trans (hV_pow p)
    have hlen_each : ∀ g ∈ (List.range i).map fun j => reconstructGate (parOfRec c₂ k p) V (n + j),
        (encGate g).length ≤ 4 * (encNat V).length + 16 := by
      intro g hg
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
      exact length_encGate_reconstructGate_le (parOfRec c₂ k p) V (n + j)
    have h1 := encList_encGate_len_le hlen_each
    rw [List.length_map, List.length_range] at h1
    have hi_le : i ≤ c₁ * (N + 1) ^ k := hi.trans (Nat.mul_le_mul_left c₁
      (Nat.pow_le_pow_left (by omega) k))
    calc _ ≤ i * (2 * (4 * (encNat V).length + 16) + 1) := h1
      _ = i * (8 * (encNat V).length + 33) := by ring
      _ ≤ (c₁ * (N + 1) ^ k) * (2 * A * (N + 1)) := Nat.mul_le_mul hi_le hV_lin
      _ = 2 * c₁ * A * ((N + 1) ^ k * (N + 1)) := by ring
      _ = 2 * c₁ * A * (N + 1) ^ (k + 1) := by rw [pow_succ]
  have houter_round : ∀ (p : List Bool × List Bool) (i : ℕ) (hi : i < c₁ * p.1.length ^ k),
      let N := p.1.length + p.2.length
      let par := parOfRec c₂ k p; let V := p.1.length + c₁ * p.1.length ^ k
      let v := par.2.1.2 + i
      let gs := (List.range i).map fun j => reconstructGate par V (par.2.1.2 + j)
      (V + 1) * (outerGateQ eg par V v + V + (encQueryPar par).length + (encNat v).length + 1) +
        (encList encGate gs).length + ((encNat i).length + 1) ^ 2 +
        ((encNat par.2.1.2).length + 1) ^ 2 + 1 ≤ Kstep * (N + 1) ^ (2 * k + 1) :=
    fun p i hi =>
      reconstructEval_outerRound hk heg_le heLog2 hKstep p i hi (hQ_le p) (hparLen p) (hV_pow p)
        (houter_state p i hi.le)
  have hfold := ComputableInO.foldlWith (encIn := encPair encBits encBits)
    (encP := encOuterP) (encA := encBool) (encL := encBits) (encB := encOuterB)
    (par := fun p : List Bool × List Bool => (parOfRec c₂ k p, p.1.length + c₁ * p.1.length ^ k))
    (list := fun p => List.replicate (c₁ * p.1.length ^ k) true)
    (init := fun _ => (0, []))
    (step := outerRecStep)
    (hpar.prod hVB) hs1List (.const (0, [])) houterStep
    (R := fun p => Kstep * (p.1.length + p.2.length + 1) ^ (2 * k + 1))
    (Q := fun p => Kstep * (p.1.length + p.2.length + 1) ^ (2 * k + 1))
    (B := fun p => KB * (p.1.length + p.2.length + 1) ^ (k + 1))
    (fun p i hi => by
      rw [List.length_replicate] at hi
      rw [List.take_replicate, Nat.min_eq_left hi.le, outerRecStep_foldl_inv]
      exact houter_round p i hi)
    (fun p i hi => by
      rw [List.length_replicate] at hi
      rw [List.take_replicate, Nat.min_eq_left hi.le, outerRecStep_foldl_inv]
      have h1 := houter_round p i hi
      have hle_mul :
          let par := parOfRec c₂ k p; let V := p.1.length + c₁ * p.1.length ^ k
          let v := par.2.1.2 + i
          outerGateQ eg par V v + V + (encQueryPar par).length + (encNat v).length + 1 ≤
            (V + 1) * (outerGateQ eg par V v + V + (encQueryPar par).length +
              (encNat v).length + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      dsimp only at h1 hle_mul ⊢; omega)
    (fun p i hi => by
      rw [List.length_replicate] at hi
      rw [List.take_replicate, Nat.min_eq_left hi, outerRecStep_foldl_inv]
      set n := p.1.length; set N := p.1.length + p.2.length; set V := n + c₁ * n ^ k
      have hpar_n : (parOfRec c₂ k p).2.1.2 = n := rfl
      have hV_lin : 8 * (encNat V).length + 33 ≤ 2 * A * (N + 1) :=
        (Nat.le_self_pow (by omega) _).trans (hV_pow p)
      have hi_le_V : (encNat i).length ≤ (encNat V).length := by
        simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (by omega)
      have hgs := houter_state p i hi
      change (encList encGate ((List.range i).map fun j =>
        reconstructGate (parOfRec c₂ k p) V (n + j))).length ≤ 2 * c₁ * A * (N + 1) ^ (k + 1)
        at hgs
      have h2A : 2 * A * (N + 1) ≤ 2 * A * (N + 1) ^ (k + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) (N + 1))
      have h2A_4A : 4 * A * (N + 1) ^ (k + 1) = 2 * (2 * A * (N + 1) ^ (k + 1)) := by ring
      have h1 : 1 ≤ (N + 1) ^ (k + 1) := Nat.one_le_pow _ _ (Nat.succ_pos N)
      have hexp : KB * (N + 1) ^ (k + 1) =
          2 * c₁ * A * (N + 1) ^ (k + 1) + 4 * A * (N + 1) ^ (k + 1) + 4 * (N + 1) ^ (k + 1) := by
        rw [hKB]; ring
      simp only [encOuterB, length_encPair, hpar_n]; omega)
  have hgs_final : ∀ p : List Bool × List Bool,
      (encList encGate (reconstructGates (parOfRec c₂ k p)
        (c₁ * p.1.length ^ k) (p.1.length + c₁ * p.1.length ^ k))).length ≤
        2 * c₁ * A * (p.1.length + p.2.length + 1) ^ (k + 1) := fun p => by
    rw [reconstructGates_eq_map]
    exact houter_state p (c₁ * p.1.length ^ k) le_rfl
  have hRecGates := reconstructEval_stageB hc₁ hk hA1 (by omega) hKstep hfold hparLen hV_pow
    hgs_final
  have hRecOut := reconstructEval_stageC hc₁ hk he7_le hg7 hpar
    (hVB.mono 1 (fun p => by
      have h1 : p.1.length + p.2.length + 1 ≤ (p.1.length + p.2.length + 1) ^ k :=
        Nat.le_self_pow (by omega) _
      have h2 := Nat.mul_le_mul_left (2 * A + 2) h1
      have h3 := Nat.mul_le_mul_right ((p.1.length + p.2.length + 1) ^ k)
        (by omega : 2 * A + 2 ≤ c₁ + 2 * A + 3)
      omega) (fun p => by
      have h1 : p.1.length + p.2.length + 1 ≤ (p.1.length + p.2.length + 1) ^ k :=
        Nat.le_self_pow (by omega) _
      have h2 := Nat.mul_le_mul_left (2 * A + 2) h1
      have h3 := Nat.mul_le_mul_right ((p.1.length + p.2.length + 1) ^ k)
        (by omega : 2 * A + 2 ≤ c₁ + 2 * A + 3)
      omega))
    hQ_le hparLen (fun p => (Nat.le_self_pow (by omega) _).trans (hV_pow p))
  exact reconstructEval_stageD hc₁ hk hee hee_le hA1 heval hRecGates hRecOut hV_pow hgs_final

/-- **Main `DTIME[n^{3k+2}]/n^{2/3}` certificate** for `reconstructEval c₁ c₂ k`:
for every `c₁, c₂, k ≥ 1`, `reconstructEval c₁ c₂ k` runs in `O((|x| + |a| + 1)^{3k+2})` time. -/
theorem exists_computableInO_reconstructEval {c₁ c₂ k : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hk : 1 ≤ k) :
    ∃ C : ℕ,
      ComputableInO (fun p : List Bool × List Bool => reconstructEval c₁ c₂ k p.1 p.2)
        (encPair encBits encBits) encBool
        (fun p => C * (p.1.length + p.2.length + 1) ^ (3 * k + 2))
        (fun p => C * (p.1.length + p.2.length + 1) ^ (3 * k + 2)) := by
  obtain ⟨eg, heg, hgate⟩ := exists_computableInO_reconstructGate
  obtain ⟨e7, he7, hg7_u⟩ := exists_computableInO_reconstructGate2 7 le_rfl
  have hg7 : ComputableInO (fun q : (QueryPar × ℕ) × ℕ => reconstructGate2 q.1.1 q.1.2 q.2 7)
      (encPair (encPair encQueryPar encNat) encNat) (encPair encNat encNat)
      (fun q => (q.1.2 + 1) * (outerGateQ e7 q.1.1 q.1.2 q.2 + q.1.2 +
        (encQueryPar q.1.1).length + (encNat q.2).length + 1))
      (fun q => outerGateQ e7 q.1.1 q.1.2 q.2 + q.1.2 +
        (encQueryPar q.1.1).length + (encNat q.2).length + 1) := by
    have hp1 := ComputableInO.fst (encPair encQueryPar encNat) encNat
    have hpar_g := (ComputableInO.fst encQueryPar encNat).comp_linear hp1
    have hVB_g := (ComputableInO.snd encQueryPar encNat).comp_linear hp1
    have hVU_g := ComputableInO.natToUnary.comp' hVB_g
    have hv_g := ComputableInO.snd (encPair encQueryPar encNat) encNat
    refine ((hg7_u.comp' ((hpar_g.prod hVU_g).prod hv_g)).of_enc_eq fun _ => rfl).mono 64
      (fun q => ?_) (fun q => ?_)
    all_goals
    · dsimp only [Function.comp_apply]
      have hlen_in : (encPair (encPair encQueryPar encNat) encNat q).length =
          2 * (2 * (encQueryPar q.1.1).length + 1 + (encNat q.1.2).length) + 1 +
            (encNat q.2).length := by
        rw [length_encPair, length_encPair]
      have hVlen : (encNat q.1.2).length ≤ q.1.2 := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
      have hS_le_T : outerGateQ e7 q.1.1 q.1.2 q.2 + q.1.2 +
          (encQueryPar q.1.1).length + (encNat q.2).length + 1 ≤
          (q.1.2 + 1) * (outerGateQ e7 q.1.1 q.1.2 q.2 + q.1.2 +
            (encQueryPar q.1.1).length + (encNat q.2).length + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      rw [hlen_in]
      omega
  obtain ⟨ee, hee, heval⟩ := exists_computableInO_evalOutput
  obtain ⟨e, he_eq⟩ : ∃ e : ℕ, e = max (max eg e7) ee := ⟨_, rfl⟩
  have he : 1 ≤ e := he_eq ▸ le_trans heg (le_trans (le_max_left _ _) (le_max_left _ _))
  have heg_le : eg ≤ e := he_eq ▸ le_trans (le_max_left eg e7) (le_max_left _ _)
  have he7_le : e7 ≤ e := he_eq ▸ le_trans (le_max_right eg e7) (le_max_left _ _)
  have hee_le_e : ee ≤ e := he_eq ▸ le_max_right _ ee
  have hs1_poly : ComputableInPolyTime (fun n : ℕ => c₁ * n ^ k) encNat encNat := by
    have hpow := ComputableInPolyTime.binary_pow.comp
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const (encOut := encUnary) k))
    exact ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.const (encOut := encNat) c₁).prod hpow)
  have hs2_poly : ComputableInPolyTime (fun m : ℕ => c₂ * m ^ k) encNat encNat := by
    have hpow := ComputableInPolyTime.binary_pow.comp
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const (encOut := encUnary) k))
    exact ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.const (encOut := encNat) c₂).prod hpow)
  have hV_poly : ComputableInPolyTime (fun n : ℕ => n + c₁ * n ^ k) encNat encNat :=
    ComputableInPolyTime.binary_add.comp (ComputableInPolyTime.id'.prod hs1_poly)
  have hW_poly : ComputableInPolyTime (fun m : ℕ => (m + c₂ * m ^ k).size) encNat encNat :=
    (ComputableInO.unaryToNat.computableInPolyTime
      ⟨fun x => x, by fun_prop, fun n => by simp [encUnary_apply]⟩
      ⟨fun x => x, by fun_prop, fun n => by simp [encUnary_apply]⟩).comp
      (ComputableInPolyTime.binary_size.comp
        (ComputableInPolyTime.binary_add.comp (ComputableInPolyTime.id'.prod hs2_poly)))
  obtain ⟨es1, hes1⟩ := exists_computableInO_pow_of_polyTime hs1_poly
  obtain ⟨es2, hes2⟩ := exists_computableInO_pow_of_polyTime hs2_poly
  obtain ⟨eV, heV⟩ := exists_computableInO_pow_of_polyTime hV_poly
  obtain ⟨eW, heW⟩ := exists_computableInO_pow_of_polyTime hW_poly
  obtain ⟨eLog, heLog_eq⟩ : ∃ eLog : ℕ, eLog = max (max (max es1 es2) (max eV eW)) (max e 3) :=
    ⟨_, rfl⟩
  have heLog_ge3 : 3 ≤ eLog := heLog_eq ▸ le_trans (le_max_right e 3) (le_max_right _ _)
  have he_le_eLog : e ≤ eLog := heLog_eq ▸ le_trans (le_max_left e 3) (le_max_right _ _)
  have hes1_le : es1 ≤ eLog :=
    heLog_eq ▸ le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hes2_le : es2 ≤ eLog :=
    heLog_eq ▸ le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have heV_le : eV ≤ eLog :=
    heLog_eq ▸ le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have heW_le : eW ≤ eLog :=
    heLog_eq ▸ le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨Clog, hClog⟩ := exists_pow_length_encNat_le eLog
  have hClog1 : 1 ≤ Clog := by
    have h0 := hClog 0
    have h1 : 1 ≤ ((encNat 0).length + 1) ^ eLog := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith
  obtain ⟨A, hA_eq⟩ : ∃ A : ℕ, A = (8 * (c₁ + c₂ + 2).size + 8 * k + 64) ^ eLog * Clog := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := hA_eq ▸ Nat.mul_pos (Nat.pow_pos (by omega)) hClog1
  obtain ⟨M2, hM2_eq⟩ : ∃ M2 : ℕ, M2 = (c₂ + 2) ^ 2 * 2 ^ (2 * k) * A := ⟨_, rfl⟩
  have hM2_ge_A : A ≤ M2 := by
    have : 1 ≤ (c₂ + 2) ^ 2 * 2 ^ (2 * k) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) Nat.one_le_two_pow
    simpa [hM2_eq] using Nat.le_mul_of_pos_left A this
  obtain ⟨Kq, hKq_eq⟩ : ∃ Kq : ℕ, Kq = 64 * M2 := ⟨_, rfl⟩
  have hpar_bounds := fun p => reconstructEval_par_bounds hc₁ hc₂ hk he heLog_ge3 he_le_eLog
    hClog hA_eq hA1 hM2_eq hM2_ge_A hKq_eq p
  have hpow_le_eLog : ∀ (q N : ℕ), q ≤ eLog →
      ((encNat N).length + 1) ^ q ≤ 2 * A * (N + 1) := by
    intro q N hq
    have h1 : (encNat N).length ≤ (encNat (N + 1)).length := by
      simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (Nat.le_succ N)
    have h2 : ((encNat N).length + 1) ^ q ≤ ((encNat (N + 1)).length + 1) ^ eLog :=
      (Nat.pow_le_pow_left (by omega) q).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hq)
    have h3 : ((encNat (N + 1)).length + 1) ^ eLog ≤ Clog * (N + 2) := hClog (N + 1)
    have hC_le_A : Clog ≤ A := hA_eq ▸ Nat.le_mul_of_pos_left Clog (Nat.pow_pos (by omega))
    have hN2 : N + 2 ≤ 2 * (N + 1) := by omega
    calc _ ≤ Clog * (N + 2) := h2.trans h3
      _ ≤ A * (2 * (N + 1)) := Nat.mul_le_mul hC_le_A hN2
      _ = 2 * A * (N + 1) := by ring
  obtain ⟨Ksetup, hKsetup_eq⟩ : ∃ Ksetup : ℕ, Ksetup = 64 * (Kq ^ 3 + c₁ + c₂ + 4) := ⟨_, rfl⟩
  have hpar : ComputableInO (parOfRec c₂ k) (encPair encBits encBits) encQueryPar
      (fun p => Ksetup * (p.1.length + p.2.length + 1) ^ 3)
      (fun p => Ksetup * (p.1.length + p.2.length + 1) ^ 3) := by
    rw [hKsetup_eq]
    exact reconstructEval_stageA (c₁ := c₁) hk hA1 (by omega) hM2_eq hM2_ge_A hKq_eq
      hes2_le heW_le hpow_le_eLog hes2 heW fun p =>
        let h := hpar_bounds p
        ⟨h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  obtain ⟨hs1List, hVB⟩ := reconstructEval_stageSetup hk hes1_le heV_le hpow_le_eLog hes1 heV
  obtain ⟨Kstep, hKstep_eq⟩ :
      ∃ Kstep : ℕ, Kstep = (c₁ + 2) * (2 * Kq + c₁ + 2 * A + 4) + 2 * c₁ * A + 4 * A + 8 := ⟨_, rfl⟩
  obtain ⟨KB, hKB_eq⟩ : ∃ KB : ℕ, KB = (2 * c₁ + 4) * A + 4 := ⟨_, rfl⟩
  exact reconstructEval_assemble hc₁ hk heg_le he7_le hee (hee_le_e.trans he_le_eLog) (by omega)
    hA1 hKstep_eq hKB_eq hgate hg7 heval hpar hs1List hVB
    (fun p => (hpar_bounds p).1) (fun p => (hpar_bounds p).2.1) (fun p => (hpar_bounds p).2.2.2.1)

/-- `PV_1` function symbol `h` realizing `reconstructEval c₁ c₂ k` on `(x, a)` (`1` for `true`,
`0` for `false`). -/
def pvReconstructEval (c₁ c₂ k : ℕ) (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hk : 1 ≤ k) : PVFunc 0 2 :=
  pvFuncOfPlain
    (fun v => if reconstructEval c₁ c₂ k (codeToBits0 (v 0)) (codeToBits0 (v 1)) then 1 else 0)
    (by
      obtain ⟨C, hcomp⟩ := exists_computableInO_reconstructEval hc₁ hc₂ hk
      have hpoly : ComputableInPolyTime
          (fun p : List Bool × List Bool => reconstructEval c₁ c₂ k p.1 p.2)
          (encPair encBits encBits) encBool :=
        hcomp.computableInPolyTime
          ⟨fun m => C * (m + 1) ^ (3 * k + 2), by fun_prop, fun p =>
            Nat.mul_le_mul_left C (Nat.pow_le_pow_left
              (by simp only [length_encPair, encBits_apply]; omega) _)⟩
          ⟨fun m => C * (m + 1) ^ (3 * k + 2), by fun_prop, fun p =>
            Nat.mul_le_mul_left C (Nat.pow_le_pow_left
              (by simp only [length_encPair, encBits_apply]; omega) _)⟩
      have hx := computableInPolyTime_codeToBits0.comp
        (computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 0)
      have ha := computableInPolyTime_codeToBits0.comp
        (computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 1)
      exact ComputableInPolyTime.ite' (hpoly.comp (hx.prod ha))
        (.const (encOut := encNat) 1) (.const (encOut := encNat) 0))

theorem pvReconstructEval_fn {c₁ c₂ k : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hk : 1 ≤ k) (x a : ℕ) :
    (pvReconstructEval c₁ c₂ k hc₁ hc₂ hk).fn ![x, a] =
      if reconstructEval c₁ c₂ k (codeToBits0 x) (codeToBits0 a) then 1 else 0 :=
  pvFuncOfPlain_fn _ _ ![x, a]

/-- `pvReconstructEval c₁ c₂ k` belongs to `IsInDTIMEAdvice (3 * k + 2)`. -/
theorem isInDTIMEAdvice_pvReconstructEval {c₁ c₂ k : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hk : 1 ≤ k) :
    IsInDTIMEAdvice (3 * k + 2) (pvReconstructEval c₁ c₂ k hc₁ hc₂ hk) := by
  obtain ⟨C, hcomp⟩ := exists_computableInO_reconstructEval hc₁ hc₂ hk
  refine isInDTIMEAdvice_of_computableInO (C := C * 2 ^ (3 * k + 2))
    (hcomp.of_enc_eq fun p => by
      simp only [pvReconstructEval_fn, codeToBits0_bitsToCode0]
      cases reconstructEval c₁ c₂ k p.1 p.2 <;> simp)
    fun x a ha => ?_
  have hadv_le : advLen x.length ≤ x.length := advLen_le x.length
  have hsum : x.length + a.length + 1 ≤ 2 * (x.length + 1) := by omega
  calc C * (x.length + a.length + 1) ^ (3 * k + 2)
      ≤ C * (2 * (x.length + 1)) ^ (3 * k + 2) :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_left hsum _)
    _ = C * 2 ^ (3 * k + 2) * (x.length + 1) ^ (3 * k + 2) := by rw [mul_pow]; ring
    _ ≤ C * 2 ^ (3 * k + 2) * (x.length + 1) ^ (3 * k + 2) + C * 2 ^ (3 * k + 2) :=
        Nat.le_add_right _ _

end Papers.arxiv_2602_19934
