module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Chau, Tai Huy Ha, Thanh Vu,
   "Associated primes and v-numbers of integral closures of powers of edge ideals",
   arXiv:2610.31901, https://arxiv.org/abs/2610.31901. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31901.IntegralGap

import Mathlib.Algebra.BigOperators.Finprod

/-!
# Arbitrarily Larger Ordinary-Power v-Numbers (`arXiv:2610.31901`)

This module constructs the family of graphs `GmGraph` (`t ≥ 4`, `k = r + 1`) witnessing arbitrarily
large positive gap `v(I(G)^t) - v(\overline{I(G)^t}) ≥ r` from Section 4 of Chau–Hà–Vu
(*Associated primes and v-numbers of integral closures of powers of edge ideals*,
`arXiv:2610.31901`).

## Main declarations

- `thm_ordinary_larger_arbitrarily`: for any `t ≥ 4`
  and `r ≥ 1`, there exists a finite simple graph `G` with
  `vNumber (G.edgeIdeal k ^ t).integralClosureIdeal + r ≤ vNumber (G.edgeIdeal k ^ t)`.

## Source correspondence

Formalizes Section 4 (`VnumberIntegralClosures.tex:739-801`) of
`VnumberIntegralClosures.tex` (`arXiv:2610.31901`):
- `\label{thm:ordinary-larger-arbitrarily}` (`739-801`): `thm_ordinary_larger_arbitrarily`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_31901

open MvPolynomial SimpleGraph

/-! ### Arbitrarily Larger `v(I(G)^t)` (`t ≥ 4`) -/

section OrdinaryLargerArbitrarily

private abbrev CoreV (t : ℕ) := Fin 3 ⊕ Fin (2 * t - 5) ⊕ Unit
private abbrev GmV (t k : ℕ) := CoreV t ⊕ (CoreV t × Fin k × Fin 2)

private def cFin {t : ℕ} (ht : 4 ≤ t) (s : Fin (2 * t - 5)) (c : ℕ) : Fin (2 * t - 5) :=
  ⟨(s.1 + c) % (2 * t - 5), Nat.mod_lt _ (by omega)⟩

private def CoreAdj (t : ℕ) : CoreV t → CoreV t → Prop
  | .inl a₁, .inl a₂ => a₁ ≠ a₂
  | .inr (.inl s₁), .inr (.inl s₂) =>
    (s₁.1 + 1) % (2 * t - 5) = s₂.1 ∨ (s₂.1 + 1) % (2 * t - 5) = s₁.1
  | .inl 0, .inr (.inr ()) => True
  | .inr (.inr ()), .inl 0 => True
  | .inr (.inl s), .inr (.inr ()) => s.1 = 0
  | .inr (.inr ()), .inr (.inl s) => s.1 = 0
  | _, _ => False

private def GmAdj (t k : ℕ) : GmV t k → GmV t k → Prop
  | .inl x, .inl y => CoreAdj t x y
  | .inl x, .inr (x', _, b) => x = x' ∧ b = 0
  | .inr (x', _, b), .inl x => x = x' ∧ b = 0
  | .inr (x₁, i₁, b₁), .inr (x₂, i₂, b₂) => x₁ = x₂ ∧ i₁ = i₂ ∧ b₁ ≠ b₂

private def GmGraph {t : ℕ} (ht : 4 ≤ t) (k : ℕ) : SimpleGraph (GmV t k) where
  Adj := GmAdj t k
  symm := ⟨fun x y h ↦ by
    rcases x with (a | s | ⟨⟩) | ⟨x₁, i₁, b₁⟩ <;> rcases y with (b | s' | ⟨⟩) | ⟨x₂, i₂, b₂⟩
    · exact h.symm
    · exact h
    · fin_cases a <;> simp_all [GmAdj, CoreAdj]
    · simp_all [GmAdj]
    · exact h
    · exact h.symm
    · exact h
    · simp_all [GmAdj]
    · fin_cases b <;> simp_all [GmAdj, CoreAdj]
    · exact h
    · exact h
    · simp_all [GmAdj]
    · simp_all [GmAdj]
    · simp_all [GmAdj]
    · simp_all [GmAdj]
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with (a | s | ⟨⟩) | ⟨x, i, b⟩
    · exact h rfl
    · have hm : 3 ≤ 2 * t - 5 := by omega
      have hlt : s.1 < 2 * t - 5 := s.2
      rcases h with h1 | h1 <;>
        · by_cases hs : s.1 + 1 < 2 * t - 5
          · rw [Nat.mod_eq_of_lt hs] at h1; omega
          · have h2 : s.1 + 1 = 2 * t - 5 := by omega
            rw [h2, Nat.mod_self] at h1; omega
    · exact h
    · exact h.2.2 rfl⟩

private lemma cFin_adj {t k : ℕ} (ht : 4 ≤ t) (s : Fin (2 * t - 5)) (c : ℕ) :
    (GmGraph ht k).Adj (.inl (.inr (.inl (cFin ht s c))))
      (.inl (.inr (.inl (cFin ht s (c + 1))))) := by
  left; change ((s.1 + c) % (2 * t - 5) + 1) % (2 * t - 5) = (s.1 + (c + 1)) % (2 * t - 5)
  rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma cFin_inj {t : ℕ} (ht : 4 ≤ t) (s : Fin (2 * t - 5)) {c₁ c₂ : ℕ}
    (hc₁ : c₁ < 2 * t - 5) (hc₂ : c₂ < 2 * t - 5) (h : cFin ht s c₁ = cFin ht s c₂) :
    c₁ = c₂ := by
  have heq : (s.1 + c₁) % (2 * t - 5) = (s.1 + c₂) % (2 * t - 5) := congrArg Fin.val h
  by_cases h1 : s.1 + c₁ < 2 * t - 5 <;> by_cases h2 : s.1 + c₂ < 2 * t - 5
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
  · have h2' : s.1 + c₂ - (2 * t - 5) < 2 * t - 5 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2'] at heq; omega
  · have h1' : s.1 + c₁ - (2 * t - 5) < 2 * t - 5 := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2] at heq; omega
  · have h1' : s.1 + c₁ - (2 * t - 5) < 2 * t - 5 := by omega
    have h2' : s.1 + c₂ - (2 * t - 5) < 2 * t - 5 := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h1',
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2'] at heq; omega

private noncomputable def gmCoreExp (t k : ℕ) : GmV t k →₀ ℕ :=
  ∑ x : CoreV t, Finsupp.single (.inl x) 1

private lemma gmCoreExp_apply (t k : ℕ) (x : CoreV t) :
    gmCoreExp t k (.inl x) = 1 ∧ ∀ i b, gmCoreExp t k (.inr (x, i, b)) = 0 := by
  classical
  refine ⟨?_, fun i b ↦ ?_⟩ <;> simp only [gmCoreExp, finsupp_sum_apply_eq, Finsupp.single_apply]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; exact ite_eq_right fun h ↦ hy (Sum.inl.inj h)
    · simp
  · exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right (by simp)

private lemma gmCoreExp_degree {t : ℕ} (ht : 4 ≤ t) (k : ℕ) :
    (gmCoreExp t k).degree = 2 * t - 1 := by
  classical
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul, mul_one, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h0 : ∑ x : Fin 3 ⊕ Fin (2 * t - 5) ⊕ Unit, ∑ i : Fin k, ∑ b : Fin 2,
      gmCoreExp t k (.inr (x, i, b)) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun b _ ↦
      (gmCoreExp_apply t k x).2 i b
  have ha : ∑ a : Fin 3, gmCoreExp t k (.inl (.inl a)) = 3 := by
    simp [fun a ↦ (gmCoreExp_apply t k (.inl a)).1]
  have hs : ∑ s : Fin (2 * t - 5), gmCoreExp t k (.inl (.inr (.inl s))) = 2 * t - 5 := by
    simp [fun s ↦ (gmCoreExp_apply t k (.inr (.inl s))).1]
  have hz : ∑ u : Unit, gmCoreExp t k (.inl (.inr (.inr u))) = 1 := by
    simp [(gmCoreExp_apply t k (.inr (.inr ()))).1]
  simp_rw [Fintype.sum_sum_type] at h0
  rw [ha, hs, hz, h0, add_zero]; omega

private lemma gm_cyc_matching_le {t k : ℕ} (ht : 4 ≤ t) (s : Fin (2 * t - 5)) (off m : ℕ)
    (hm : off + 2 * m ≤ 2 * t - 5) (w : GmV t k) :
    ((∑ j : Fin m, (Finsupp.single (.inl (.inr (.inl (cFin ht s (off + 2 * j.1))))) (1 : ℕ) +
      Finsupp.single (.inl (.inr (.inl (cFin ht s (off + 2 * j.1 + 1))))) 1)) : _ →₀ ℕ) w ≤
      match w with
      | .inl (.inr (.inl sw)) =>
        if ∃ c, c < off + 2 * m ∧ off ≤ c ∧ sw = cFin ht s c then 1 else 0
      | _ => 0 := by
  classical
  rw [finsupp_sum_apply_eq]
  rcases w with (aw | sw | ⟨⟩) | ⟨xw, iw, bw⟩
  · exact (Finset.sum_eq_zero fun j _ ↦ by simp).le
  · dsimp only
    split_ifs with hsw
    · let S : Finset (Fin m × Fin 2) := Finset.univ.filter fun p ↦
        cFin ht s (off + 2 * p.1.1 + p.2.1) = sw
      have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ by
        have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
        have heq := cFin_inj ht s (by omega) (by omega) (h1.trans h2.symm)
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      calc ∑ j : Fin m, ((Finsupp.single (.inl (.inr (.inl (cFin ht s (off + 2 * j.1)))) :
              GmV t k) (1 : ℕ) +
            Finsupp.single (.inl (.inr (.inl (cFin ht s (off + 2 * j.1 + 1)))) : GmV t k) 1) :
              GmV t k →₀ ℕ) (.inl (.inr (.inl sw)))
          = ∑ p : Fin m × Fin 2,
              if cFin ht s (off + 2 * p.1.1 + p.2.1) = sw then 1 else 0 := by
            rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Fin.sum_univ_two]
            simp only [Fin.val_zero, add_zero, Fin.val_one, Finsupp.add_apply,
              Finsupp.single_apply, Sum.inl.injEq, Sum.inr.injEq]
        _ = S.card := by simp only [S, Finset.card_filter]
        _ ≤ 1 := hcard
    · refine (Finset.sum_eq_zero fun j _ ↦ ?_).le
      have h1 : cFin ht s (off + 2 * j.1) ≠ sw := fun h ↦
        hsw ⟨off + 2 * j.1, by omega, by omega, h.symm⟩
      have h2 : cFin ht s (off + 2 * j.1 + 1) ≠ sw := fun h ↦
        hsw ⟨off + 2 * j.1 + 1, by omega, by omega, h.symm⟩
      simp [Finsupp.add_apply, h1, h2]
  · exact (Finset.sum_eq_zero fun j _ ↦ by simp).le
  · exact (Finset.sum_eq_zero fun j _ ↦ by simp).le

private lemma gm_core_or_nonz_mem_pow {fld : Type*} [Field fld] {t k : ℕ} (ht : 4 ≤ t)
    (v : GmV t k) (hv : (∃ x, v = .inl x) ∨ ∃ x i, x ≠ .inr (.inr ()) ∧ v = .inr (x, i, 0)) :
    monomial (gmCoreExp t k + Finsupp.single v (1 : ℕ)) (1 : fld) ∈
      (GmGraph ht k).edgeIdeal fld ^ t := by
  let G := GmGraph ht k; let I := G.edgeIdeal fld
  have hcomb : ∀ (L : List (GmV t k × GmV t k)) (s : Fin (2 * t - 5)) (off m : ℕ),
      (∀ e ∈ L, G.Adj e.1 e.2) → off + 2 * m ≤ 2 * t - 5 → L.length + m = t →
      (∀ w : GmV t k, ((L.map fun e ↦ Finsupp.single e.1 (1 : ℕ) + Finsupp.single e.2 1).sum :
          GmV t k →₀ ℕ) w +
        (match w with
          | .inl (.inr (.inl sw)) =>
            if ∃ c, c < off + 2 * m ∧ off ≤ c ∧ sw = cFin ht s c then 1 else 0
          | _ => 0) ≤ (gmCoreExp t k + Finsupp.single v (1 : ℕ)) w) →
      monomial (gmCoreExp t k + Finsupp.single v (1 : ℕ)) (1 : fld) ∈ I ^ t := by
    intro L s off m hL hm hlen hle
    classical
    have hcyc := finset_edges_mem_pow (R := fld) (G := G) (Finset.univ : Finset (Fin m))
      (fun j ↦ (.inl (.inr (.inl (cFin ht s (off + 2 * j.1)))),
        .inl (.inr (.inl (cFin ht s (off + 2 * j.1 + 1))))))
      (fun j _ ↦ cFin_adj ht s (off + 2 * j.1))
    have hpow : I ^ t = I ^ L.length * I ^ m := by rw [← pow_add, hlen]
    have hmul : monomial ((L.map fun e ↦ Finsupp.single e.1 (1 : ℕ) +
        Finsupp.single e.2 1).sum + ∑ j : Fin m,
          (Finsupp.single (.inl (.inr (.inl (cFin ht s (off + 2 * j.1))))) (1 : ℕ) +
            Finsupp.single (.inl (.inr (.inl (cFin ht s (off + 2 * j.1 + 1))))) 1))
        (1 : fld) ∈ I ^ t := by
      rw [hpow, ← one_mul (1 : fld), ← monomial_mul_monomial]
      exact Ideal.mul_mem_mul (list_edges_mem_pow L hL) (by simpa using hcyc)
    exact monomial_one_mem_of_le (fun w ↦ by
      simpa only [Finsupp.add_apply] using
        (Nat.add_le_add_left (gm_cyc_matching_le ht s off m hm w) _).trans (hle w)) hmul
  classical
  let s0 : Fin (2 * t - 5) := ⟨0, by omega⟩
  have hcyc_ne0 : ∀ (s : Fin (2 * t - 5)) {c₀ c : ℕ}, c₀ < 2 * t - 5 → c < 2 * t - 5 →
      c₀ ≠ c → cFin ht s c₀ ≠ cFin ht s c := fun s {_ _} hc₀ hc hne h ↦ hne (cFin_inj ht s hc₀ hc h)
  rcases hv with ⟨x, rfl⟩ | ⟨x, i, hxne, rfl⟩
  · rcases x with a | s | ⟨⟩
    · refine hcomb [(.inl (.inl a), .inl (.inl (a + 1))), (.inl (.inl a), .inl (.inl (a + 2))),
          (.inl (.inr (.inr ())), .inl (.inr (.inl s0)))] s0 1 (t - 3) ?_ (by omega)
        (by simp; omega) (fun w ↦ ?_)
      · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact show G.Adj _ _ from by fin_cases a <;> simp [G, GmGraph, GmAdj, CoreAdj]
        · exact show G.Adj _ _ from by fin_cases a <;> simp [G, GmGraph, GmAdj, CoreAdj]
        · exact show G.Adj _ _ from by simp [G, GmGraph, GmAdj, CoreAdj, s0]
      · rcases w with (aw | sw | ⟨⟩) | ⟨xw, iw, bw⟩
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            Finsupp.add_apply, Finsupp.single_apply, (gmCoreExp_apply t k (.inl aw)).1]
          fin_cases a <;> fin_cases aw <;> simp
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            Finsupp.add_apply, Finsupp.single_apply, (gmCoreExp_apply t k (.inr (.inl sw))).1]
          by_cases hsw : s0 = sw
          · subst hsw
            have h0 : ¬ ∃ c, c < 1 + 2 * (t - 3) ∧ 1 ≤ c ∧ s0 = cFin ht s0 c := by
              rintro ⟨c, hc1, hc2, hc⟩
              have h00 : cFin ht s0 0 = s0 := Fin.ext (by simp [cFin, Nat.mod_eq_of_lt s0.2])
              exact hcyc_ne0 s0 (c₀ := 0) (c := c) (by omega) (by omega) (by omega) (h00.trans hc)
            rw [ite_eq_right h0]; simp
          · simp [hsw]; split_ifs <;> omega
        · simp [Finsupp.add_apply, (gmCoreExp_apply t k (.inr (.inr ()))).1]
        · simp [Finsupp.add_apply, (gmCoreExp_apply t k xw).2 iw bw]
    · refine hcomb [(.inl (.inr (.inr ())), .inl (.inl 0)), (.inl (.inl 1), .inl (.inl 2)),
          (.inl (.inr (.inl s)), .inl (.inr (.inl (cFin ht s 1)))),
          (.inl (.inr (.inl (cFin ht s (2 * t - 6)))), .inl (.inr (.inl s)))]
        s 2 (t - 4) ?_ (by omega) (by simp; omega) (fun w ↦ ?_)
      · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact show G.Adj _ _ from by simp [G, GmGraph, GmAdj, CoreAdj]
        · exact show G.Adj _ _ from by simp [G, GmGraph, GmAdj, CoreAdj]
        · have h0 : cFin ht s 0 = s := Fin.ext (by simp [cFin, Nat.mod_eq_of_lt s.2])
          have hadj0 := cFin_adj (k := k) ht s 0
          rwa [h0] at hadj0
        · simpa [show cFin ht s (2 * t - 6 + 1) = s from Fin.ext (by
            simp [cFin, show s.1 + (2 * t - 6 + 1) = s.1 + (2 * t - 5) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt s.2])] using cFin_adj (k := k) ht s (2 * t - 6)
      · rcases w with (aw | sw | ⟨⟩) | ⟨xw, iw, bw⟩
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            Finsupp.add_apply, Finsupp.single_apply, (gmCoreExp_apply t k (.inl aw)).1]
          fin_cases aw <;> simp
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            Finsupp.add_apply, Finsupp.single_apply, (gmCoreExp_apply t k (.inr (.inl sw))).1]
          have h00 : cFin ht s 0 = s := Fin.ext (by simp [cFin, Nat.mod_eq_of_lt s.2])
          by_cases hsw : s = sw
          · subst hsw
            have h0 : ¬ ∃ c, c < 2 + 2 * (t - 4) ∧ 2 ≤ c ∧ s = cFin ht s c := by
              rintro ⟨c, hc1, hc2, hc⟩
              exact hcyc_ne0 s (c₀ := 0) (c := c) (by omega) (by omega) (by omega) (h00.trans hc)
            have h1 : cFin ht s 1 ≠ s := fun h ↦
              hcyc_ne0 s (c₀ := 0) (c := 1) (by omega) (by omega) (by omega) (h00.trans h.symm)
            have h2 : cFin ht s (2 * t - 6) ≠ s := fun h ↦
              hcyc_ne0 s (c₀ := 0) (c := 2 * t - 6) (by omega) (by omega) (by omega)
                (h00.trans h.symm)
            rw [ite_eq_right h0]; simp [h1, h2]
          · by_cases hin : ∃ c, c < 2 + 2 * (t - 4) ∧ 2 ≤ c ∧ sw = cFin ht s c
            · obtain ⟨c, hc1, hc2, rfl⟩ := hin
              have h1 := hcyc_ne0 s (c₀ := 1) (c := c) (by omega) (by omega) (by omega)
              have h2 := hcyc_ne0 s (c₀ := 2 * t - 6) (c := c) (by omega) (by omega) (by omega)
              have hin' : ∃ c_1, c_1 < 2 + 2 * (t - 4) ∧ 2 ≤ c_1 ∧
                  cFin ht s c = cFin ht s c_1 := ⟨c, hc1, hc2, rfl⟩
              rw [ite_eq_left hin']; simp [hsw, h1, h2]
            · rw [ite_eq_right hin]
              have h12 : ¬ (cFin ht s 1 = sw ∧ cFin ht s (2 * t - 6) = sw) := fun ⟨a, b⟩ ↦
                hcyc_ne0 s (c₀ := 1) (c := 2 * t - 6) (by omega) (by omega) (by omega)
                  (a.trans b.symm)
              by_cases h1 : cFin ht s 1 = sw <;> by_cases h2 : cFin ht s (2 * t - 6) = sw
              · exact absurd ⟨h1, h2⟩ h12
              · simp [hsw, h1, h2]
              · simp [hsw, h1, h2]
              · simp [hsw, h1, h2]
        · simp [Finsupp.add_apply, (gmCoreExp_apply t k (.inr (.inr ()))).1]
        · simp [Finsupp.add_apply, (gmCoreExp_apply t k xw).2 iw bw]
    · refine hcomb [(.inl (.inr (.inr ())), .inl (.inl 0)), (.inl (.inl 1), .inl (.inl 2)),
          (.inl (.inr (.inr ())), .inl (.inr (.inl s0)))] s0 1 (t - 3) ?_ (by omega)
        (by simp; omega) (fun w ↦ ?_)
      · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> simp [G, GmGraph, GmAdj, CoreAdj, s0]
      · rcases w with (aw | sw | ⟨⟩) | ⟨xw, iw, bw⟩
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            Finsupp.add_apply, Finsupp.single_apply, (gmCoreExp_apply t k (.inl aw)).1]
          fin_cases aw <;> simp
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            Finsupp.add_apply, Finsupp.single_apply, (gmCoreExp_apply t k (.inr (.inl sw))).1]
          by_cases hsw : s0 = sw
          · subst hsw
            have h0 : ¬ ∃ c, c < 1 + 2 * (t - 3) ∧ 1 ≤ c ∧ s0 = cFin ht s0 c := by
              rintro ⟨c, hc1, hc2, hc⟩
              have h00 : cFin ht s0 0 = s0 := Fin.ext (by simp [cFin, Nat.mod_eq_of_lt s0.2])
              exact hcyc_ne0 s0 (c₀ := 0) (c := c) (by omega) (by omega) (by omega) (h00.trans hc)
            rw [ite_eq_right h0]; simp
          · simp [hsw]; split_ifs <;> omega
        · simp [Finsupp.add_apply, (gmCoreExp_apply t k (.inr (.inr ()))).1]
        · simp [Finsupp.add_apply, (gmCoreExp_apply t k xw).2 iw bw]
  · rcases x with a | s | ⟨⟩
    · refine hcomb [(.inr (.inl a, i, 0), .inl (.inl a)),
          (.inl (.inl (a + 1)), .inl (.inl (a + 2))),
          (.inl (.inr (.inr ())), .inl (.inr (.inl s0)))] s0 1 (t - 3) ?_ (by omega)
        (by simp; omega) (fun w ↦ ?_)
      · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact ⟨rfl, rfl⟩
        · exact show G.Adj _ _ from by fin_cases a <;> simp [G, GmGraph, GmAdj, CoreAdj]
        · exact show G.Adj _ _ from by simp [G, GmGraph, GmAdj, CoreAdj, s0]
      · rcases w with (aw | sw | ⟨⟩) | ⟨xw, iw, bw⟩
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            Finsupp.add_apply, Finsupp.single_apply, (gmCoreExp_apply t k (.inl aw)).1]
          fin_cases a <;> fin_cases aw <;> simp
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            Finsupp.add_apply, Finsupp.single_apply, (gmCoreExp_apply t k (.inr (.inl sw))).1]
          by_cases hsw : s0 = sw
          · subst hsw
            have h0 : ¬ ∃ c, c < 1 + 2 * (t - 3) ∧ 1 ≤ c ∧ s0 = cFin ht s0 c := by
              rintro ⟨c, hc1, hc2, hc⟩
              have h00 : cFin ht s0 0 = s0 := Fin.ext (by simp [cFin, Nat.mod_eq_of_lt s0.2])
              exact hcyc_ne0 s0 (c₀ := 0) (c := c) (by omega) (by omega) (by omega) (h00.trans hc)
            rw [ite_eq_right h0]; simp
          · simp [hsw]; split_ifs <;> omega
        · simp [Finsupp.add_apply, (gmCoreExp_apply t k (.inr (.inr ()))).1]
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            Finsupp.add_apply, Finsupp.single_apply, (gmCoreExp_apply t k xw).2 iw bw]
          by_cases hxx : (.inr (.inl a, i, 0) : GmV t k) = .inr (xw, iw, bw) <;> simp [hxx]
    · refine hcomb [(.inr (.inr (.inl s), i, 0), .inl (.inr (.inl s))),
          (.inl (.inr (.inr ())), .inl (.inl 0)), (.inl (.inl 1), .inl (.inl 2))]
        s 1 (t - 3) ?_ (by omega) (by simp; omega) (fun w ↦ ?_)
      · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact ⟨rfl, rfl⟩
        · exact show G.Adj _ _ from by simp [G, GmGraph, GmAdj, CoreAdj]
        · exact show G.Adj _ _ from by simp [G, GmGraph, GmAdj, CoreAdj]
      · rcases w with (aw | sw | ⟨⟩) | ⟨xw, iw, bw⟩
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            Finsupp.add_apply, Finsupp.single_apply, (gmCoreExp_apply t k (.inl aw)).1]
          fin_cases aw <;> simp
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            Finsupp.add_apply, Finsupp.single_apply, (gmCoreExp_apply t k (.inr (.inl sw))).1]
          by_cases hsw : s = sw
          · subst hsw
            have h0 : ¬ ∃ c, c < 1 + 2 * (t - 3) ∧ 1 ≤ c ∧ s = cFin ht s c := by
              rintro ⟨c, hc1, hc2, hc⟩
              have h00 : cFin ht s 0 = s := Fin.ext (by simp [cFin, Nat.mod_eq_of_lt s.2])
              exact hcyc_ne0 s (c₀ := 0) (c := c) (by omega) (by omega) (by omega) (h00.trans hc)
            rw [ite_eq_right h0]; simp
          · simp [hsw]; split_ifs <;> omega
        · simp [Finsupp.add_apply, (gmCoreExp_apply t k (.inr (.inr ()))).1]
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            Finsupp.add_apply, Finsupp.single_apply, (gmCoreExp_apply t k xw).2 iw bw]
          by_cases hxx : (.inr (.inr (.inl s), i, 0) : GmV t k) = .inr (xw, iw, bw) <;> simp [hxx]
    · exact absurd rfl hxne

/-- **Arbitrarily larger ordinary-power `v`-number**:
for any fixed `t ≥ 4` and `r ≥ 1`, there exists a finite simple graph `G` such that
`vNumber (G.edgeIdeal k ^ t).integralClosureIdeal + r ≤ vNumber (G.edgeIdeal k ^ t)`. -/
theorem thm_ordinary_larger_arbitrarily {k : Type*} [Field k] {t r : ℕ}
    (ht : 4 ≤ t) (hr : 1 ≤ r) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      vNumber (G.edgeIdeal k ^ t).integralClosureIdeal + r ≤ vNumber (G.edgeIdeal k ^ t) := by
  classical
  let m := r + 1; let G := GmGraph ht m; let I := G.edgeIdeal k
  let J := (I ^ t).integralClosureIdeal; let f_exp := gmCoreExp t m
  have hvJ_le : vNumber J ≤ 2 * t - 1 := by
    let P : Ideal (MvPolynomial (GmV t m) k) :=
      coordVarIdeal k {v : GmV t m | ∃ x, v = .inl x ∨ ∃ i, v = .inr (x, i, 0)}
    have hP_prime : P.IsPrime := isPrime_coordVarIdeal k _
    have hcol : J.colon ({monomial f_exp (1 : k)} : Set (MvPolynomial (GmV t m) k)) = P := by
      refine le_antisymm (fun g hg ↦ ?_) ?_
      · have hcolMon :=
          ((isMonomialIdeal_edgeIdeal (R := k) G).isMonomialIdeal_integralClosureIdeal_pow
            t).isMonomialIdeal_colon_singleton_monomial f_exp
        rw [(isMonomialIdeal_coordVarIdeal k _).mem_iff]; intro β hβ
        have hβ_col := hcolMon.mem_iff.mp hg β hβ
        rw [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, one_mul] at hβ_col
        by_contra hnot; rw [mem_coordVarIdeal_iff] at hnot
        push Not at hnot; obtain ⟨β', hβ', hall⟩ := hnot
        rw [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hβ'
        rw [hβ'] at hall
        let y : GmV t m → ℝ := fun v ↦ match v with | .inl _ => 1 / 2 | .inr (_, _, 0) => 1 | _ => 0
        have hy : y ∈ coveringPolyhedron G := by
          refine mem_coveringPolyhedron_iff.mpr ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩
          · rcases v with x | ⟨x, i, b⟩
            · norm_num [y]
            · fin_cases b <;> norm_num [y]
          · rcases u with xu | ⟨xu, iu, bu⟩ <;> rcases v with xv | ⟨xv, iv, bv⟩
            · norm_num [y]
            · fin_cases bv
              · simp [G, GmGraph, GmAdj] at huv; simp [y]
              · simp [G, GmGraph, GmAdj] at huv
            · fin_cases bu
              · simp [G, GmGraph, GmAdj] at huv; simp [y]
              · simp [G, GmGraph, GmAdj] at huv
            · fin_cases bu <;> fin_cases bv <;> simp [G, GmGraph, GmAdj] at huv <;> simp [y]
        have hsum_y : ∑ᶠ v : GmV t m, ((β + f_exp) v : ℝ) * y v = ((2 * t - 1 : ℕ) : ℝ) / 2 := by
          rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
          simp_rw [Fintype.sum_prod_type]
          have h1 : ∑ x : CoreV t, ((β + f_exp) (.inl x) : ℝ) * y (.inl x) =
              ((2 * t - 1 : ℕ) : ℝ) / 2 := by
            have hx0 : ∀ x : CoreV t, β (.inl x) = 0 := fun x ↦
              by_contra fun hnz ↦ hnz (hall (.inl x) ⟨x, .inl rfl⟩)
            have hs : ∑ x : CoreV t, ((β + f_exp) (.inl x) : ℝ) * y (.inl x) =
                ∑ _x : CoreV t, (1 / 2 : ℝ) := Finset.sum_congr rfl fun x _ ↦ by
              simp [f_exp, (gmCoreExp_apply t m x).1, y, hx0 x]
            rw [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hcard : Fintype.card (CoreV t) = 2 * t - 1 := by
              simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
            rw [hcard]; ring
          have h0 : ∑ x : CoreV t, ∑ i : Fin m, ∑ b : Fin 2,
              ((β + f_exp) (.inr (x, i, b)) : ℝ) * y (.inr (x, i, b)) = 0 :=
            Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun i _ ↦ by
              rw [Fin.sum_univ_two]
              have hx0 : β (.inr (x, i, 0)) = 0 := by_contra fun hnz ↦
                hnz (hall (.inr (x, i, 0)) ⟨x, .inr ⟨i, rfl⟩⟩)
              simp [f_exp, (gmCoreExp_apply t m x).2, y, hx0]
          rw [h1, h0, add_zero]
        have hlt := ((lem_criterion_int G t (β + f_exp)).mp hβ_col).trans
          ((fracMatchingNum_le_sum_covering hy).trans_eq hsum_y)
        have hlt' : ((2 * t - 1 : ℕ) : ℝ) / 2 < (t : ℝ) := by
          have : ((2 * t - 1 : ℕ) : ℝ) < (2 * t : ℝ) := by
            exact_mod_cast (by omega : 2 * t - 1 < 2 * t)
          linarith
        linarith
      · dsimp only [P]; rw [coordVarIdeal_def, Ideal.span_le]; rintro _ ⟨v, hv, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial,
          one_mul, add_comm]
        rcases hv with ⟨x, rfl | ⟨i, rfl⟩⟩
        · exact Ideal.le_integralClosureIdeal _
            (gm_core_or_nonz_mem_pow (fld := k) ht (.inl x) (.inl ⟨x, rfl⟩))
        · by_cases hxz : x = .inr (.inr ())
          · subst hxz
            let zEdge : G.edgeSet := ⟨s(.inr (.inr (.inr ()), i, 0), .inl (.inr (.inr ()))),
              ⟨rfl, rfl⟩⟩
            let triEdge : Fin 3 → G.edgeSet := fun a ↦
              ⟨s(.inl (.inl a), .inl (.inl (a + 1))), by
                fin_cases a <;> simp [G, GmGraph, GmAdj, CoreAdj]⟩
            let cycEdge : Fin (2 * t - 5) → G.edgeSet := fun s ↦
              ⟨s(.inl (.inr (.inl s)), .inl (.inr (.inl (cFin ht s 1)))),
                by simpa [cFin, Nat.mod_eq_of_lt s.2] using cFin_adj (k := m) ht s 0⟩
            have htri_inj : Function.Injective triEdge := fun a₁ a₂ h ↦ by
              rcases Sym2.eq_iff.mp (congrArg (fun e : G.edgeSet ↦ (e.1 : Sym2 _)) h) with
                ⟨ha, _⟩ | ⟨ha, hb⟩
              · exact Sum.inl.inj (Sum.inl.inj ha)
              · exfalso
                have ha' := Sum.inl.inj (Sum.inl.inj ha)
                have hb' := Sum.inl.inj (Sum.inl.inj hb)
                fin_cases a₁ <;> fin_cases a₂ <;> revert ha' hb' <;> decide
            have hcyc_inj : Function.Injective cycEdge := fun s₁ s₂ h ↦ by
              rcases Sym2.eq_iff.mp (congrArg (fun e : G.edgeSet ↦ (e.1 : Sym2 _)) h) with
                ⟨hs, _⟩ | ⟨hs₁, hs₂⟩
              · exact Sum.inl.inj (Sum.inr.inj (Sum.inl.inj hs))
              · have h1 : s₁ = cFin ht s₂ 1 := Sum.inl.inj (Sum.inr.inj (Sum.inl.inj hs₁))
                have h2 : cFin ht s₁ 1 = s₂ := Sum.inl.inj (Sum.inr.inj (Sum.inl.inj hs₂))
                have hc2 : s₁ = cFin ht s₁ 2 := by
                  conv_lhs => rw [h1, ← h2]
                  ext; simp [cFin, Nat.mod_add_mod, Nat.add_assoc]
                have hc0 : s₁ = cFin ht s₁ 0 := Fin.ext (by simp [cFin, Nat.mod_eq_of_lt s₁.2])
                have := cFin_inj ht s₁ (c₁ := 0) (c₂ := 2) (by omega) (by omega)
                  (hc0.symm.trans hc2)
                omega
            let T_tri := Finset.univ.image triEdge; let T_cyc := Finset.univ.image cycEdge
            let zwt : G.edgeSet → ℝ := fun e ↦
              (if e = zEdge then 1 else 0) + (if e ∈ T_tri then 1 / 2 else 0) +
                (if e ∈ T_cyc then 1 / 2 else 0)
            have hcard_le2 : ∀ (S : Finset G.edgeSet) (w : GmV t m)
                [Fintype {e : G.edgeSet // w ∈ (e : Sym2 _)}] (E2 : Finset G.edgeSet),
                (∀ e ∈ S, w ∈ (e : Sym2 _) → e ∈ E2) → E2.card ≤ 2 →
                (∑ e : {e : G.edgeSet // w ∈ (e : Sym2 _)},
                  if e.1 ∈ S then (1 / 2 : ℝ) else 0) ≤ 1 := fun S w _ E2 hsub hE2 ↦ by
              rw [← Finset.sum_filter]
              have hcard : (Finset.univ.filter fun e : {e : G.edgeSet // w ∈ (e : Sym2 _)} ↦
                  e.1 ∈ S).card ≤ 2 := by
                rw [← Finset.card_image_of_injOn (fun _ _ _ _ h ↦ Subtype.ext h)]
                exact (Finset.card_le_card fun e he ↦ by
                  obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
                  exact hsub e'.1 (Finset.mem_filter.mp he').2 e'.2).trans hE2
              have hle2 : ((Finset.univ.filter fun e : {e : G.edgeSet // w ∈ (e : Sym2 _)} ↦
                  e.1 ∈ S).card : ℝ) ≤ 2 := by exact_mod_cast hcard
              rw [Finset.sum_const, nsmul_eq_mul]
              exact (mul_le_mul_of_nonneg_right hle2 (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq
                (by norm_num)
            have hzwt : IsFracMatching G
                ⇑(f_exp + Finsupp.single (.inr (.inr (.inr ()), i, 0) : GmV t m) (1 : ℕ)) zwt := by
              refine (isFracMatching_iff G _ zwt).mpr ⟨fun e ↦ by
                dsimp only [zwt]; split_ifs <;> norm_num, fun w ↦ ?_⟩
              rw [finsum_eq_sum_of_fintype]
              simp only [zwt, Finset.sum_add_distrib]
              have hz_sum : (∑ e : {e : G.edgeSet // w ∈ (e : Sym2 _)},
                  if e.1 = zEdge then (1 : ℝ) else 0) ≤
                  if w = .inr (.inr (.inr ()), i, 0) ∨ w = .inl (.inr (.inr ()))
                  then 1 else 0 := by
                split_ifs with hw
                · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                  have h1 : (Finset.univ.filter fun e : {e : G.edgeSet // w ∈ (e : Sym2 _)} ↦
                      e.1 = zEdge).card ≤ 1 := Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦
                    Subtype.ext ((Finset.mem_filter.mp he₁).2.trans
                      (Finset.mem_filter.mp he₂).2.symm)
                  exact_mod_cast h1
                · exact (Finset.sum_eq_zero fun e _ ↦ ite_eq_right fun he ↦ hw (by
                    have := e.2; rw [he, Sym2.mem_iff] at this; exact this)).le
              have htri_sum : (∑ e : {e : G.edgeSet // w ∈ (e : Sym2 _)},
                  if e.1 ∈ T_tri then (1 / 2 : ℝ) else 0) ≤
                  if ∃ a, w = .inl (.inl a) then 1 else 0 := by
                split_ifs with hw
                · obtain ⟨aw, rfl⟩ := hw
                  refine hcard_le2 T_tri (.inl (.inl aw)) {triEdge aw, triEdge (aw + 2)}
                    (fun e he hwe ↦ ?_) Finset.card_le_two
                  obtain ⟨a₁, -, rfl⟩ := Finset.mem_image.mp he
                  rcases Sym2.mem_iff.mp hwe with h | h
                  · have := Sum.inl.inj (Sum.inl.inj h); subst this
                    exact Finset.mem_insert_self _ _
                  · have h1 : aw = a₁ + 1 := Sum.inl.inj (Sum.inl.inj h)
                    have h2 : a₁ = aw + 2 := by
                      revert h1; fin_cases aw <;> fin_cases a₁ <;> decide
                    subst h2; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                · exact (Finset.sum_eq_zero fun e _ ↦ ite_eq_right fun he ↦ hw (by
                    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp he
                    have hmem := e.2; rw [← ha] at hmem
                    rcases Sym2.mem_iff.mp hmem with h | h <;> exact ⟨_, h⟩)).le
              have hcyc_sum : (∑ e : {e : G.edgeSet // w ∈ (e : Sym2 _)},
                  if e.1 ∈ T_cyc then (1 / 2 : ℝ) else 0) ≤
                  if ∃ s, w = .inl (.inr (.inl s)) then 1 else 0 := by
                split_ifs with hw
                · obtain ⟨sw, rfl⟩ := hw
                  let sprev : Fin (2 * t - 5) := ⟨(sw.1 + (2 * t - 6)) % (2 * t - 5),
                    Nat.mod_lt _ (by omega)⟩
                  refine hcard_le2 T_cyc (.inl (.inr (.inl sw))) {cycEdge sw, cycEdge sprev}
                    (fun e he hwe ↦ ?_) Finset.card_le_two
                  obtain ⟨s₁, -, rfl⟩ := Finset.mem_image.mp he
                  rcases Sym2.mem_iff.mp hwe with h | h
                  · have := Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h)); subst this
                    exact Finset.mem_insert_self _ _
                  · have hsw1 : sw = cFin ht s₁ 1 := Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h))
                    have hs1 : s₁ = sprev := by
                      ext
                      simp only [sprev, hsw1, cFin, Nat.mod_add_mod,
                        show s₁.1 + 1 + (2 * t - 6) = s₁.1 + (2 * t - 5) by omega,
                        Nat.add_mod_right, Nat.mod_eq_of_lt s₁.2]
                    subst hs1; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                · exact (Finset.sum_eq_zero fun e _ ↦ ite_eq_right fun he ↦ hw (by
                    obtain ⟨s, -, hs⟩ := Finset.mem_image.mp he
                    have hmem := e.2; rw [← hs] at hmem
                    rcases Sym2.mem_iff.mp hmem with h | h <;> exact ⟨_, h⟩)).le
              refine (add_le_add (add_le_add hz_sum htri_sum) hcyc_sum).trans ?_
              rcases w with (aw | sw | ⟨⟩) | ⟨xw, iw, bw⟩
              · simp [f_exp, (gmCoreExp_apply t m (.inl aw)).1]
              · simp [f_exp, (gmCoreExp_apply t m (.inr (.inl sw))).1]
              · simp [f_exp, (gmCoreExp_apply t m (.inr (.inr ()))).1]
              · simp only [f_exp, Finsupp.add_apply, (gmCoreExp_apply t m xw).2 iw bw, zero_add,
                  Finsupp.single_apply, reduceCtorEq, or_false, exists_false, ↓reduceIte, add_zero]
                by_cases h : (.inr (xw, iw, bw) : GmV t m) = .inr (.inr (.inr ()), i, 0)
                · simp [h]
                · simp [h, Ne.symm h]
            have htot_sum : ∑ᶠ e : G.edgeSet, zwt e = (t : ℝ) := by
              rw [finsum_eq_sum_of_fintype]
              simp only [zwt, Finset.sum_add_distrib]
              have h1 : (∑ e : G.edgeSet, if e = zEdge then (1 : ℝ) else 0) = 1 := by simp
              have h2 : (∑ e : G.edgeSet, if e ∈ T_tri then (1 / 2 : ℝ) else 0) = 3 * (1 / 2) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
                  Finset.univ_inter, Finset.card_image_of_injective _ htri_inj]; simp
              have h3 : (∑ e : G.edgeSet, if e ∈ T_cyc then (1 / 2 : ℝ) else 0) =
                  ((2 * t - 5 : ℕ) : ℝ) * (1 / 2) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
                  Finset.univ_inter, Finset.card_image_of_injective _ hcyc_inj]; simp
              rw [h1, h2, h3]
              have hcast : ((2 * t - 5 : ℕ) : ℝ) = 2 * (t : ℝ) - 5 := by
                have : 5 ≤ 2 * t := by omega
                rw [Nat.cast_sub this]; push_cast; ring
              rw [hcast]; ring
            exact (lem_criterion_int G t _).mpr
              (htot_sum.symm.le.trans (le_fracMatchingNum_of_isFracMatching hzwt))
          · exact Ideal.le_integralClosureIdeal _
              (gm_core_or_nonz_mem_pow (fld := k) ht (.inr (x, i, 0)) (.inr ⟨x, i, hxz, rfl⟩))
    have hP_ass : P ∈ associatedPrimes (MvPolynomial (GmV t m) k) (MvPolynomial (GmV t m) k ⧸ J) :=
      by rw [← Ideal.ideal_associatedPrimes_eq_quotient, Submodule.AssociatePrimes.mem_iff,
           Submodule.isAssociatedPrime_iff]
         exact ⟨hP_prime, monomial f_exp 1, hcol.symm⟩
    exact (vNumber_le_localVNumber hP_ass).trans
      ((localVNumber_le_of_monomial hcol).trans_eq (gmCoreExp_degree ht m))
  have hvIt_ge : 2 * t - 1 + (m - 1) ≤ vNumber (I ^ t) := by
    have hIt_ne : I ^ t ≠ ⊤ := fun htop ↦ by
      have hle : I ^ t ≤ coordVarIdeal k (Set.univ : Set (GmV t m)) :=
        (Ideal.pow_le_self (by omega)).trans (by
          dsimp only [I]; rw [edgeIdeal_def, coordVarIdeal_def, Ideal.span_le]
          rintro _ ⟨u, v, -, rfl⟩
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨u, Set.mem_univ u, rfl⟩))
      exact (isPrime_coordVarIdeal k Set.univ).ne_top (top_unique (htop ▸ hle))
    obtain ⟨Q, hQ_ass, -, β, hβ_deg, hcol⟩ := exists_isAssociatedPrime_vNumber_eq
      ((isMonomialIdeal_edgeIdeal (R := k) G).pow t) hIt_ne
    have hQ_prime : Q.IsPrime := hQ_ass.isPrime
    have hI_le_Q : I ≤ Q := hQ_prime.le_of_pow_le (n := t)
      ((Ideal.le_colon (S := {monomial β (1 : k)})).trans hcol.le)
    have hβ_notI : monomial β (1 : k) ∉ I ^ t := fun hmem ↦ hQ_prime.one_notMem
      (hcol ▸ Submodule.mem_colon_singleton.mpr (by simpa using hmem))
    let Ω : Finset (CoreV t) := Finset.univ.filter fun x ↦ β (.inl x) = 0
    have hmem_one_of : ∀ (u v : Fin t → GmV t m) (γ : GmV t m →₀ ℕ),
        (∑ l : Fin t, (Finsupp.single (u l) (1 : ℕ) + Finsupp.single (v l) 1)) ≤ γ →
        ∀ j v', (v' = u j ∨ v' = v j) → 1 ≤ γ v' := fun u v γ hle j v' hv' ↦ by
      have h1 : 1 ≤ ((∑ l : Fin t, (Finsupp.single (u l) (1 : ℕ) +
          Finsupp.single (v l) (1 : ℕ))) : _ →₀ ℕ) v' := by
        rw [finsupp_sum_apply_eq]
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
        rcases hv' with rfl | rfl <;> simp [Finsupp.add_apply, Finsupp.single_apply]
      exact h1.trans (hle v')
    have hbranch : ∀ (x : CoreV t) (i : Fin m), β (.inl x) = 0 →
        β (.inr (x, i, 0)) = 0 → β (.inr (x, i, 1)) = 0 → False := fun x i hx h0 h1 ↦ by
      have hmulQ : X (.inr (x, i, 0)) * X (.inr (x, i, 1)) ∈ Q :=
        hI_le_Q (mul_X_mem_edgeIdeal_of_adj k (by simp [G, GmGraph, GmAdj]))
      have hw : ∃ w ∈ ({(.inr (x, i, 0)), (.inr (x, i, 1))} : Set (GmV t m)),
          (X w : MvPolynomial (GmV t m) k) ∈ Q := by
        rcases hQ_prime.mem_or_mem hmulQ with h | h
        · exact ⟨_, Set.mem_insert _ _, h⟩
        · exact ⟨_, Set.mem_insert_of_mem _ (Set.mem_singleton _), h⟩
      obtain ⟨w, hw_mem, hwQ⟩ := hw
      have hwI : monomial (β + Finsupp.single w (1 : ℕ)) (1 : k) ∈ I ^ t := by
        rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial,
          one_mul, add_comm] at hwQ
        exact hwQ
      obtain ⟨u, v, hadj, hle⟩ := mem_edgeIdeal_pow_iff_exists_edges.mp hwI
      have hno_w : ∀ j, u j ≠ w ∧ v j ≠ w := fun j ↦ by
        have hnb0 : ∀ v', G.Adj w v' → (β + Finsupp.single w (1 : ℕ) : _ →₀ ℕ) v' = 0 :=
          fun v' hadjv' ↦ by
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hadjv'.ne.symm, add_zero]
            rcases hw_mem with rfl | rfl
            · rcases v' with xv' | ⟨xv', iv', bv'⟩
              · rcases hadjv' with ⟨rfl, _⟩; exact hx
              · rcases hadjv' with ⟨rfl, rfl, hne⟩
                have : bv' = 1 := by fin_cases bv' <;> simp_all
                subst this; exact h1
            · rcases v' with xv' | ⟨xv', iv', bv'⟩
              · simp [G, GmGraph, GmAdj] at hadjv'
              · rcases hadjv' with ⟨rfl, rfl, hne⟩
                have : bv' = 0 := by fin_cases bv' <;> simp_all
                subst this; exact h0
        refine ⟨fun huj ↦ ?_, fun hvj ↦ ?_⟩
        · have := (hmem_one_of u v _ hle j (v j) (.inr rfl)).trans_eq (hnb0 (v j) (huj ▸ hadj j))
          omega
        · have := (hmem_one_of u v _ hle j (u j) (.inl rfl)).trans_eq
            (hnb0 (u j) (hvj ▸ (hadj j).symm))
          omega
      refine hβ_notI (mem_edgeIdeal_pow_iff_exists_edges.mpr ⟨u, v, hadj, fun z ↦ ?_⟩)
      by_cases hzw : z = w
      · subst hzw; rw [finsupp_sum_apply_eq]
        have hz0 : ∑ j : Fin t, ((Finsupp.single (u j) (1 : ℕ) + Finsupp.single (v j) 1) : _ →₀ ℕ)
            z = 0 := Finset.sum_eq_zero fun j _ ↦ by
          simp [Finsupp.add_apply, (hno_w j).1, (hno_w j).2]
        rw [hz0]; exact Nat.zero_le _
      · have := hle z; rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hzw, add_zero] at this
    have hdeg_split : β.degree = (∑ x : CoreV t, β (.inl x)) +
        ∑ x : CoreV t, ∑ i : Fin m, (β (.inr (x, i, 0)) + β (.inr (x, i, 1))) := by
      rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp only [smul_eq_mul, mul_one]
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun x _ ↦ by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ ↦ Fin.sum_univ_two _)
    by_cases hΩ : Ω.Nonempty
    · have hΩ_ge : 1 ≤ Ω.card := Finset.card_pos.mpr hΩ
      have hcore : 2 * t - 1 - Ω.card ≤ ∑ x : CoreV t, β (.inl x) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Ω)]
        have hnot : (Finset.univ.filter fun x ↦ x ∉ Ω).card ≤
            ∑ x ∈ Finset.univ.filter (· ∉ Ω), β (.inl x) := by
          rw [Finset.card_eq_sum_ones]
          refine Finset.sum_le_sum fun x hx ↦ Nat.one_le_iff_ne_zero.mpr ?_
          simpa [Ω] using (Finset.mem_filter.mp hx).2
        have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (CoreV t)))
          (p := (· ∈ Ω))
        have hΩeq : Finset.univ.filter (· ∈ Ω) = Ω := by ext; simp
        have htot : Fintype.card (CoreV t) = 2 * t - 1 := by
          simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
        rw [hΩeq, Finset.card_univ, htot] at hcard; omega
      have hbr : Ω.card * m ≤ ∑ x : CoreV t, ∑ i : Fin m,
          (β (.inr (x, i, 0)) + β (.inr (x, i, 1))) := by
        calc Ω.card * m = ∑ _x ∈ Ω, m := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ x ∈ Ω, ∑ i : Fin m, (β (.inr (x, i, 0)) + β (.inr (x, i, 1))) :=
            Finset.sum_le_sum fun x hx ↦ by
              calc m = ∑ _i : Fin m, 1 := by simp
                _ ≤ ∑ i : Fin m, (β (.inr (x, i, 0)) + β (.inr (x, i, 1))) :=
                  Finset.sum_le_sum fun i _ ↦ by
                    by_contra! hlt
                    exact hbranch x i (Finset.mem_filter.mp hx).2 (by omega) (by omega)
          _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ Ω)
      have hΩ_le : Ω.card ≤ 2 * t - 1 := by
        have := Finset.card_le_univ Ω
        have htot : Fintype.card (CoreV t) = 2 * t - 1 := by
          simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
        omega
      have hmul : Ω.card + (m - 1) ≤ Ω.card * m := by
        obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨r, rfl⟩
        have : 1 * m' ≤ Ω.card * m' := Nat.mul_le_mul_right m' hΩ_ge
        rw [hm']; simp only [Nat.succ_sub_one, Nat.mul_succ]; omega
      rw [← hβ_deg, hdeg_split]; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hΩ
      have hcore_ge : ∀ x : CoreV t, 1 ≤ β (.inl x) := fun x ↦ Nat.one_le_iff_ne_zero.mpr fun h0 ↦
        Finset.notMem_empty x (hΩ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      have hf_le : f_exp ≤ β := fun v ↦ by
        rcases v with x | ⟨x, i, b⟩
        · dsimp only [f_exp]; rw [(gmCoreExp_apply t m x).1]; exact hcore_ge x
        · dsimp only [f_exp]; rw [(gmCoreExp_apply t m x).2 i b]; exact Nat.zero_le _
      have hcore_eq : ∀ x : CoreV t, β (.inl x) = 1 := fun x ↦ by
        by_contra! hgt
        have h2 : 2 ≤ β (.inl x) := by have := hcore_ge x; omega
        have hle' : f_exp + Finsupp.single (.inl x) (1 : ℕ) ≤ β := fun w ↦ by
          by_cases hw : w = .inl x
          · subst hw
            simp only [f_exp, Finsupp.add_apply, Finsupp.single_eq_same, (gmCoreExp_apply t m x).1]
            exact h2
          · simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne hw] using hf_le w
        exact hβ_notI (monomial_one_mem_of_le hle'
          (gm_core_or_nonz_mem_pow ht (.inl x) (.inl ⟨x, rfl⟩)))
      have hnonz0 : ∀ x : CoreV t, x ≠ .inr (.inr ()) → ∀ i : Fin m, β (.inr (x, i, 0)) = 0 :=
        fun x hxz i ↦ by
          by_contra! hpos
          have hle' : f_exp + Finsupp.single (.inr (x, i, 0)) (1 : ℕ) ≤ β := fun w ↦ by
            by_cases hw : w = .inr (x, i, 0)
            · subst hw
              simp only [f_exp, Finsupp.add_apply, Finsupp.single_eq_same,
                (gmCoreExp_apply t m x).2]
              exact Nat.one_le_iff_ne_zero.mpr hpos
            · simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne hw] using hf_le w
          exact hβ_notI (monomial_one_mem_of_le hle'
            (gm_core_or_nonz_mem_pow ht (.inr (x, i, 0)) (.inr ⟨x, i, hxz, rfl⟩)))
      have hz_not_both : ∀ j : Fin m,
          β (.inr (.inr (.inr ()), j, 0)) = 0 ∨ β (.inr (.inr (.inr ()), j, 1)) = 0 := fun j ↦ by
        by_contra! hboth; exfalso; apply hβ_notI
        let u3 : Fin 3 → GmV t m :=
          ![.inr (.inr (.inr ()), j, 0), .inl (.inr (.inr ())), .inl (.inl 1)]
        let v3 : Fin 3 → GmV t m :=
          ![.inr (.inr (.inr ()), j, 1), .inl (.inl 0), .inl (.inl 2)]
        let s0 : Fin (2 * t - 5) := ⟨0, by omega⟩
        let uC : Fin (t - 3) → GmV t m := fun l ↦
          .inl (.inr (.inl (cFin ht s0 (2 * l.1))))
        let vC : Fin (t - 3) → GmV t m := fun l ↦
          .inl (.inr (.inl (cFin ht s0 (2 * l.1 + 1))))
        have ht_eq : 3 + (t - 3) = t := by omega
        have hmem_add : monomial β (1 : k) ∈ I ^ (3 + (t - 3)) := by
          refine prod_edges_mem_edgeIdeal_pow (Fin.addCases u3 uC) (Fin.addCases v3 vC)
            (fun idx ↦ ?_) (fun w ↦ ?_)
          · cases idx using Fin.addCases with
            | left l =>
              fin_cases l <;> simp [u3, v3, G, GmGraph, GmAdj, CoreAdj]
            | right l =>
              simpa [uC, vC] using cFin_adj (k := m) ht s0 (2 * l.1)
          · rw [Fin.sum_univ_add]
            have hL_eq : (∑ l : Fin 3,
                ((if Fin.addCases u3 uC (Fin.castAdd (t - 3) l) = w then 1 else 0) +
                 (if Fin.addCases v3 vC (Fin.castAdd (t - 3) l) = w then 1 else 0))) =
                ∑ l : Fin 3, ((if u3 l = w then 1 else 0) + (if v3 l = w then 1 else 0)) :=
              Finset.sum_congr rfl fun l _ ↦ by simp
            have hR_eq : (∑ l : Fin (t - 3),
                ((if Fin.addCases u3 uC (Fin.natAdd 3 l) = w then 1 else 0) +
                 (if Fin.addCases v3 vC (Fin.natAdd 3 l) = w then 1 else 0))) =
                ∑ l : Fin (t - 3),
                  ((if uC l = w then 1 else 0) + (if vC l = w then 1 else 0)) :=
              Finset.sum_congr rfl fun l _ ↦ by simp
            rw [hL_eq, hR_eq, Fin.sum_univ_three]
            have hu3_0 : u3 0 = .inr (.inr (.inr ()), j, 0) := rfl
            have hv3_0 : v3 0 = .inr (.inr (.inr ()), j, 1) := rfl
            have hu3_1 : u3 1 = .inl (.inr (.inr ())) := rfl
            have hv3_1 : v3 1 = .inl (.inl 0) := rfl
            have hu3_2 : u3 2 = .inl (.inl 1) := rfl
            have hv3_2 : v3 2 = .inl (.inl 2) := rfl
            rw [hu3_0, hv3_0, hu3_1, hv3_1, hu3_2, hv3_2]
            have hR_le : (∑ l : Fin (t - 3),
                ((if uC l = w then 1 else 0) + (if vC l = w then 1 else 0))) ≤
                match w with | .inl (.inr (.inl _)) => 1 | _ => 0 := by
              rcases w with (aw | sw | ⟨⟩) | ⟨xw, iw, bw⟩
              · exact (Finset.sum_eq_zero fun l _ ↦ by simp [uC, vC]).le
              · have hcm := gm_cyc_matching_le (k := m) ht s0 0 (t - 3) (by omega)
                  (.inl (.inr (.inl sw)))
                have hsum_eq : (∑ l : Fin (t - 3),
                    ((if uC l = .inl (.inr (.inl sw)) then 1 else 0) +
                     (if vC l = .inl (.inr (.inl sw)) then 1 else 0))) =
                    ((∑ l : Fin (t - 3),
                      (Finsupp.single (.inl (.inr (.inl (cFin ht s0 (0 + 2 * l.1)))) : GmV t m) 1 +
                       Finsupp.single (.inl (.inr (.inl (cFin ht s0 (0 + 2 * l.1 + 1)))) :
                         GmV t m) 1)) : GmV t m →₀ ℕ) (.inl (.inr (.inl sw))) := by
                  rw [finsupp_sum_apply_eq]
                  refine Finset.sum_congr rfl fun l _ ↦ ?_
                  simp only [zero_add, uC, vC, Finsupp.add_apply, Finsupp.single_apply]
                rw [hsum_eq]
                refine hcm.trans ?_
                dsimp only; split_ifs <;> omega
              · exact (Finset.sum_eq_zero fun l _ ↦ by simp [uC, vC]).le
              · exact (Finset.sum_eq_zero fun l _ ↦ by simp [uC, vC]).le
            rcases w with (aw | sw | ⟨⟩) | ⟨xw, iw, bw⟩
            · have hR0 : (∑ l : Fin (t - 3), ((if uC l = .inl (.inl aw) then 1 else 0) +
                  (if vC l = .inl (.inl aw) then 1 else 0))) = 0 := Nat.eq_zero_of_le_zero hR_le
              rw [hR0, add_zero, hcore_eq (.inl aw)]
              fin_cases aw <;> simp
            · rw [hcore_eq (.inr (.inl sw))]
              simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, add_zero, zero_add]
              dsimp only at hR_le
              exact hR_le
            · have hR0 : (∑ l : Fin (t - 3), ((if uC l = .inl (.inr (.inr ())) then 1 else 0) +
                  (if vC l = .inl (.inr (.inr ())) then 1 else 0))) = 0 :=
                Nat.eq_zero_of_le_zero hR_le
              rw [hR0, add_zero, hcore_eq (.inr (.inr ()))]
              simp
            · have hR0 : (∑ l : Fin (t - 3), ((if uC l = .inr (xw, iw, bw) then 1 else 0) +
                  (if vC l = .inr (xw, iw, bw) then 1 else 0))) = 0 :=
                Nat.eq_zero_of_le_zero hR_le
              rw [hR0, add_zero]
              by_cases hxz : xw = .inr (.inr ())
              · subst hxz; by_cases hij : iw = j
                · subst hij; have h0 := hboth.1; have h1 := hboth.2
                  fin_cases bw <;> simp <;> omega
                · simp [Ne.symm hij]
              · simp [Ne.symm hxz]
        exact (congrArg (I ^ ·) ht_eq) ▸ hmem_add
      have hz_br : ∀ i : Fin m,
          1 ≤ β (.inr (.inr (.inr ()), i, 0)) + β (.inr (.inr (.inr ()), i, 1)) := fun i ↦ by
        by_contra! h0; have hi0 : β (.inr (.inr (.inr ()), i, 0)) = 0 := by omega
        have hi1 : β (.inr (.inr (.inr ()), i, 1)) = 0 := by omega
        have hmulQ : X (.inr (.inr (.inr ()), i, 0)) * X (.inr (.inr (.inr ()), i, 1)) ∈ Q :=
          hI_le_Q (mul_X_mem_edgeIdeal_of_adj k (by simp [G, GmGraph, GmAdj]))
        have hw : ∃ w ∈ ({(.inr (.inr (.inr ()), i, 0)),
            (.inr (.inr (.inr ()), i, 1))} : Set (GmV t m)),
            (X w : MvPolynomial (GmV t m) k) ∈ Q := by
          rcases hQ_prime.mem_or_mem hmulQ with h | h
          · exact ⟨_, Set.mem_insert _ _, h⟩
          · exact ⟨_, Set.mem_insert_of_mem _ (Set.mem_singleton _), h⟩
        obtain ⟨w, hw_mem, hwQ⟩ := hw
        have hwI : monomial (β + Finsupp.single w (1 : ℕ)) (1 : k) ∈ I ^ t := by
          rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial,
            one_mul, add_comm] at hwQ
          exact hwQ
        obtain ⟨u, v, hadj, hle⟩ := mem_edgeIdeal_pow_iff_exists_edges.mp hwI
        let β' := β + Finsupp.single w (1 : ℕ)
        have hβ'core : ∀ x : CoreV t, β' (.inl x) = 1 := fun x ↦ by
          have : (.inl x : GmV t m) ≠ w := by rcases hw_mem with rfl | rfl <;> simp
          simp [β', Finsupp.add_apply, Finsupp.single_eq_of_ne this, hcore_eq x]
        have hβ'nz0 : ∀ x ≠ .inr (.inr ()), ∀ j, β' (.inr (x, j, 0)) = 0 := fun x hxz j ↦ by
          have : (.inr (x, j, 0) : GmV t m) ≠ w := by
            rcases hw_mem with rfl | rfl <;> simp [hxz]
          simp [β', Finsupp.add_apply, Finsupp.single_eq_of_ne this, hnonz0 x hxz j]
        have hβ'z : ∀ j, β' (.inr (.inr (.inr ()), j, 0)) = 0 ∨
            β' (.inr (.inr (.inr ()), j, 1)) = 0 := fun j ↦ by
          by_cases hji : j = i
          · subst hji; rcases hw_mem with rfl | rfl
            · right; simp [β', Finsupp.add_apply, hi1]
            · left; simp [β', Finsupp.add_apply, hi0]
          · rcases hz_not_both j with h | h
            · left; have : (.inr (.inr (.inr ()), j, 0) : GmV t m) ≠ w := by
                rcases hw_mem with rfl | rfl <;> simp [hji]
              simp [β', Finsupp.add_apply, Finsupp.single_eq_of_ne this, h]
            · right; have : (.inr (.inr (.inr ()), j, 1) : GmV t m) ≠ w := by
                rcases hw_mem with rfl | rfl <;> simp [hji]
              simp [β', Finsupp.add_apply, Finsupp.single_eq_of_ne this, h]
        let Sz : Finset (Fin t) := Finset.univ.filter fun j ↦
          u j = .inl (.inr (.inr ())) ∨ v j = .inl (.inr (.inr ()))
        let Stri : Finset (Fin t) := Finset.univ.filter fun j ↦
          (∃ a, u j = .inl (.inl a)) ∧ ∃ b, v j = .inl (.inl b)
        let Scyc : Finset (Fin t) := Finset.univ.filter fun j ↦
          (∃ s, u j = .inl (.inr (.inl s))) ∧ ∃ s', v j = .inl (.inr (.inl s'))
        have hcov : Finset.univ ⊆ Sz ∪ Stri ∪ Scyc := fun j _ ↦ by
          have hu1 := hmem_one_of u v β' hle j (u j) (.inl rfl)
          have hv1 := hmem_one_of u v β' hle j (v j) (.inr rfl)
          rcases hu : u j with (au | su | ⟨⟩) | ⟨xu, iu, bu⟩ <;>
            rcases hv : v j with (av | sv | ⟨⟩) | ⟨xv, iv, bv⟩
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨au, hu⟩, ⟨av, hv⟩⟩))
          · exfalso; have := hadj j; rw [hu, hv] at this; simp [G, GmGraph, GmAdj, CoreAdj] at this
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr hv⟩))
          · exfalso; have := hadj j; rw [hu, hv] at this; rcases this with ⟨rfl, rfl⟩
            have := hβ'nz0 (.inl au) (by simp) iv; rw [hv, this] at hv1; omega
          · exfalso; have := hadj j; rw [hu, hv] at this; simp [G, GmGraph, GmAdj, CoreAdj] at this
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨su, hu⟩, ⟨sv, hv⟩⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr hv⟩))
          · exfalso; have := hadj j; rw [hu, hv] at this; rcases this with ⟨rfl, rfl⟩
            have := hβ'nz0 (.inr (.inl su)) (by simp) iv; rw [hv, this] at hv1; omega
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl hu⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl hu⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl hu⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl hu⟩))
          · exfalso; have := hadj j; rw [hu, hv] at this; rcases this with ⟨rfl, rfl⟩
            have := hβ'nz0 (.inl av) (by simp) iu; rw [hu, this] at hu1; omega
          · exfalso; have := hadj j; rw [hu, hv] at this; rcases this with ⟨rfl, rfl⟩
            have := hβ'nz0 (.inr (.inl sv)) (by simp) iu; rw [hu, this] at hu1; omega
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr hv⟩))
          · exfalso; have := hadj j; rw [hu, hv] at this; rcases this with ⟨rfl, rfl, hne⟩
            have h01 : ∀ b : Fin 2, b = 0 ∨ b = 1 := fun b ↦ by fin_cases b <;> simp
            by_cases hxz : xu = .inr (.inr ())
            · subst hxz; rcases hβ'z iu with h0 | h1
              · rcases h01 bu with rfl | rfl <;> rcases h01 bv with rfl | rfl
                · exact hne rfl
                · rw [hu, h0] at hu1; omega
                · rw [hv, h0] at hv1; omega
                · exact hne rfl
              · rcases h01 bu with rfl | rfl <;> rcases h01 bv with rfl | rfl
                · exact hne rfl
                · rw [hv, h1] at hv1; omega
                · rw [hu, h1] at hu1; omega
                · exact hne rfl
            · rcases h01 bu with rfl | rfl <;> rcases h01 bv with rfl | rfl
              · exact hne rfl
              · have := hβ'nz0 xu hxz iu; rw [hu, this] at hu1; omega
              · have := hβ'nz0 xu hxz iu; rw [hv, this] at hv1; omega
              · exact hne rfl
        have hSz_le : Sz.card ≤ 1 := by
          have hz_le1 : (∑ j : Fin t, ((if u j = .inl (.inr (.inr ())) then 1 else 0) +
              (if v j = .inl (.inr (.inr ())) then 1 else 0))) ≤ 1 := by
            have := hle (.inl (.inr (.inr ())))
            rw [finsupp_sum_apply_eq, hβ'core (.inr (.inr ()))] at this
            refine le_trans ?_ this
            exact Finset.sum_le_sum fun j _ ↦ by
              simp [Finsupp.add_apply, Finsupp.single_apply]
          have h1 : ∀ j ∈ Sz, 1 ≤ (if u j = .inl (.inr (.inr ())) then 1 else 0) +
              (if v j = .inl (.inr (.inr ())) then 1 else 0) := fun j hj ↦ by
            rcases (Finset.mem_filter.mp hj).2 with h | h <;> simp [h]
          calc Sz.card = ∑ _j ∈ Sz, 1 := by simp
            _ ≤ ∑ j ∈ Sz, ((if u j = .inl (.inr (.inr ())) then 1 else 0) +
                (if v j = .inl (.inr (.inr ())) then 1 else 0)) := Finset.sum_le_sum h1
            _ ≤ ∑ j : Fin t, ((if u j = .inl (.inr (.inr ())) then 1 else 0) +
                (if v j = .inl (.inr (.inr ())) then 1 else 0)) :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            _ ≤ 1 := hz_le1
        have hStri_le : Stri.card ≤ 1 := by
          have hsum_le3 : 2 * Stri.card ≤ 3 := by
            calc 2 * Stri.card = ∑ _j ∈ Stri, 2 := by simp [mul_comm]
              _ ≤ ∑ j ∈ Stri, ∑ a : Fin 3, ((if u j = .inl (.inl a) then 1 else 0) +
                  (if v j = .inl (.inl a) then 1 else 0)) := Finset.sum_le_sum fun j hj ↦ by
                obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (Finset.mem_filter.mp hj).2
                rw [Finset.sum_add_distrib]
                have ha' : ∑ x : Fin 3, (if u j = .inl (.inl x) then 1 else 0) = 1 := by
                  rw [Finset.sum_eq_single a (fun x _ hx ↦ ite_eq_right fun h ↦ by
                    rw [ha] at h; exact hx (Sum.inl.inj (Sum.inl.inj h.symm)))
                    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
                  simp [ha]
                have hb' : ∑ x : Fin 3, (if v j = .inl (.inl x) then 1 else 0) = 1 := by
                  rw [Finset.sum_eq_single b (fun x _ hx ↦ ite_eq_right fun h ↦ by
                    rw [hb] at h; exact hx (Sum.inl.inj (Sum.inl.inj h.symm)))
                    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
                  simp [hb]
                omega
              _ ≤ ∑ j : Fin t, ∑ a : Fin 3, ((if u j = .inl (.inl a) then 1 else 0) +
                  (if v j = .inl (.inl a) then 1 else 0)) :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ _)
              _ = ∑ a : Fin 3, ∑ j : Fin t, ((if u j = .inl (.inl a) then 1 else 0) +
                  (if v j = .inl (.inl a) then 1 else 0)) := Finset.sum_comm
              _ ≤ ∑ a : Fin 3, β' (.inl (.inl a)) := Finset.sum_le_sum fun a _ ↦ by
                have := hle (.inl (.inl a)); rw [finsupp_sum_apply_eq] at this
                refine le_trans ?_ this
                exact Finset.sum_le_sum fun j _ ↦ by
                  simp [Finsupp.add_apply, Finsupp.single_apply]
              _ = 3 := by simp [hβ'core]
          omega
        have hScyc_le : Scyc.card ≤ t - 3 := by
          have hsum_lecyc : 2 * Scyc.card ≤ 2 * t - 5 := by
            calc 2 * Scyc.card = ∑ _j ∈ Scyc, 2 := by simp [mul_comm]
              _ ≤ ∑ j ∈ Scyc, ∑ s : Fin (2 * t - 5),
                  ((if u j = .inl (.inr (.inl s)) then 1 else 0) +
                   (if v j = .inl (.inr (.inl s)) then 1 else 0)) :=
                Finset.sum_le_sum fun j hj ↦ by
                  obtain ⟨⟨s, hs⟩, ⟨s', hs'⟩⟩ := (Finset.mem_filter.mp hj).2
                  rw [Finset.sum_add_distrib]
                  have hs1 : ∑ x : Fin (2 * t - 5),
                      (if u j = .inl (.inr (.inl x)) then 1 else 0) = 1 := by
                    rw [Finset.sum_eq_single s (fun x _ hx ↦ ite_eq_right fun h ↦ by
                      rw [hs] at h; exact hx (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h.symm))))
                      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
                    simp [hs]
                  have hs2 : ∑ x : Fin (2 * t - 5),
                      (if v j = .inl (.inr (.inl x)) then 1 else 0) = 1 := by
                    rw [Finset.sum_eq_single s' (fun x _ hx ↦ ite_eq_right fun h ↦ by
                      rw [hs'] at h; exact hx (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h.symm))))
                      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
                    simp [hs']
                  omega
              _ ≤ ∑ j : Fin t, ∑ s : Fin (2 * t - 5),
                  ((if u j = .inl (.inr (.inl s)) then 1 else 0) +
                   (if v j = .inl (.inr (.inl s)) then 1 else 0)) :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ _)
              _ = ∑ s : Fin (2 * t - 5), ∑ j : Fin t,
                  ((if u j = .inl (.inr (.inl s)) then 1 else 0) +
                   (if v j = .inl (.inr (.inl s)) then 1 else 0)) := Finset.sum_comm
              _ ≤ ∑ s : Fin (2 * t - 5), β' (.inl (.inr (.inl s))) :=
                Finset.sum_le_sum fun s _ ↦ by
                  have := hle (.inl (.inr (.inl s))); rw [finsupp_sum_apply_eq] at this
                  refine le_trans ?_ this
                  exact Finset.sum_le_sum fun j _ ↦ by
                    simp [Finsupp.add_apply, Finsupp.single_apply]
              _ = 2 * t - 5 := by simp [hβ'core]
          omega
        have ht_le : t ≤ (Sz ∪ Stri ∪ Scyc).card := by
          simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card hcov
        have hunion : (Sz ∪ Stri ∪ Scyc).card ≤ Sz.card + Stri.card + Scyc.card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        omega
      have h1 : 2 * t - 1 ≤ ∑ x : CoreV t, β (.inl x) := by
        calc 2 * t - 1 = Fintype.card (CoreV t) := by
              simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
          _ = ∑ _x : CoreV t, 1 := by simp
          _ ≤ ∑ x : CoreV t, β (.inl x) := Finset.sum_le_sum fun x _ ↦ hcore_ge x
      have h2 : m ≤ ∑ x : CoreV t, ∑ i : Fin m, (β (.inr (x, i, 0)) + β (.inr (x, i, 1))) := by
        calc m = ∑ _i : Fin m, 1 := by simp
          _ ≤ ∑ i : Fin m, (β (.inr (.inr (.inr ()), i, 0)) + β (.inr (.inr (.inr ()), i, 1))) :=
            Finset.sum_le_sum fun i _ ↦ hz_br i
          _ ≤ _ := Finset.single_le_sum
            (f := fun x : CoreV t ↦ ∑ i : Fin m, (β (.inr (x, i, 0)) + β (.inr (x, i, 1))))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ((.inr (.inr ()) : CoreV t)))
      rw [← hβ_deg, hdeg_split]; omega
  let e := Fintype.equivFin (GmV t m)
  refine ⟨Fintype.card (GmV t m), G.comap e.symm, ?_⟩
  have hiso : G ≃g G.comap e.symm := ⟨e, fun {u v} ↦ by simp⟩
  rw [← (vNumber_edgeIdeal_pow_eq_of_iso hiso t).1, ← (vNumber_edgeIdeal_pow_eq_of_iso hiso t).2]
  have hr_eq : r = m - 1 := by omega
  rw [hr_eq]; exact (Nat.add_le_add_right hvJ_le (m - 1)).trans hvIt_ge

end OrdinaryLargerArbitrarily

end Papers.arxiv_2610_31901

end
