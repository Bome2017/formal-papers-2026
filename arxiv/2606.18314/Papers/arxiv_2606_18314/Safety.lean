module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Bugra Kilictas, "Repair
   Entropy in Dynamic Geometric Nearest-Neighbour Structures", arXiv:2606.18314,
   https://arxiv.org/abs/2606.18314. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18314.Defs

/-!
# Validity-Radius Safety and Tightness (`lem:safe` and `thm:safe`)

Formalizes Lemma 1 (`\label{lem:safe}`, `main.tex:146-158`) and Theorem 1 (`\label{thm:safe}`,
`main.tex:444-460`) for `arXiv:2606.18314`:

* **Sufficiency (`lemma_safe_strict_uniqueness`, `lemma_safe`, `lemma_safe_canonical`)**: If
  every point moves by at most `ε` (`∀ j, dist (p j) (p' j) ≤ ε`) and `c_i > 4 * ε`, then the
  pre-step nearest neighbour `cert.nn` becomes the strictly unique nearest neighbour of `i` in `p'`,
  so `nn_i` cannot change under any valid nearest-neighbour selector.
* **Tightness (`theorem_safe_tightness`, `theorem_safe`)**: For any dimension `d ≥ 1`, any
  `N ≥ 3` points, any step bound `ε > 0`, and any `η ∈ [0, 4)`, there exists a configuration of
  `N` pairwise distinct points in `ℝ^d` with clearance `c_i = η * ε` and a valid `ε`-bounded
  step after which a former runner-up becomes strictly closer to `i` than `nn_i`.
-/

public section

namespace Papers.arxiv_2606_18314

section Safety

variable {X : Type*} [PseudoMetricSpace X]

/-- **Triangle-inequality separation (`lem:safe`, `main.tex:146-158`)**: if every point moves by
at most `ε` and `4 * ε < cert.clearance`, then `cert.nn` is strictly closer to `p' i` than every
other point `k ≠ i, cert.nn`. -/
theorem lemma_safe_strict_uniqueness {N : ℕ} {p p' : Fin N → X} {i : Fin N}
    {cert : NNCertificate N} {ε : ℝ} (hcert : IsValidNNCertificate p i cert)
    (hstep : ∀ j : Fin N, dist (p j) (p' j) ≤ ε) (hsafe : 4 * ε < cert.clearance)
    {k : Fin N} (hki : k ≠ i) (hknn : k ≠ cert.nn) :
    dist (p' i) (p' cert.nn) < dist (p' i) (p' k) := by
  have h1 : dist (p' i) (p' cert.nn) ≤ cert.d₁ + 2 * ε := by
    have htri : dist (p' i) (p' cert.nn) ≤
        dist (p' i) (p i) + dist (p i) (p cert.nn) + dist (p cert.nn) (p' cert.nn) :=
      dist_triangle4 (p' i) (p i) (p cert.nn) (p' cert.nn)
    have hi : dist (p' i) (p i) ≤ ε := (dist_comm (p' i) (p i)).trans_le (hstep i)
    have hnn : dist (p cert.nn) (p' cert.nn) ≤ ε := hstep cert.nn
    linarith [hcert.d₁_eq]
  have hkmem : k ∈ (Finset.univ.erase i).erase cert.nn :=
    Finset.mem_erase.mpr ⟨hknn, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
  have h2 : cert.d₂ - 2 * ε ≤ dist (p' i) (p' k) := by
    have htri : dist (p i) (p k) ≤
        dist (p i) (p' i) + dist (p' i) (p' k) + dist (p' k) (p k) :=
      dist_triangle4 (p i) (p' i) (p' k) (p k)
    have hd2 : cert.d₂ ≤ dist (p i) (p k) := hcert.d₂_le k hkmem
    have hi : dist (p i) (p' i) ≤ ε := hstep i
    have hk : dist (p' k) (p k) ≤ ε := (dist_comm (p' k) (p k)).trans_le (hstep k)
    linarith
  have hgap : cert.d₁ + 2 * ε < cert.d₂ - 2 * ε := by
    have hc : 4 * ε < cert.d₂ - cert.d₁ := hsafe
    linarith
  linarith

/-- **Lemma 1 (`lem:safe`, `main.tex:146-158`)**: under `4 * ε < cert.clearance`, any valid
post-step nearest neighbour `j` of `i` must equal `cert.nn`. -/
theorem lemma_safe {N : ℕ} {p p' : Fin N → X} {i : Fin N} {cert : NNCertificate N} {ε : ℝ}
    (hcert : IsValidNNCertificate p i cert) (hstep : ∀ j : Fin N, dist (p j) (p' j) ≤ ε)
    (hsafe : 4 * ε < cert.clearance) {j : Fin N} (hj : IsNearestNeighbor p' i j) :
    j = cert.nn := by
  by_contra hne
  obtain ⟨hji, hjmin⟩ := isNearestNeighbor_iff.mp hj
  have hlt := lemma_safe_strict_uniqueness hcert hstep hsafe hji hne
  have hnn_ne : cert.nn ≠ i := (Finset.mem_erase.mp hcert.nn_mem).1
  have hle : dist (p' i) (p' j) ≤ dist (p' i) (p' cert.nn) := hjmin cert.nn hnn_ne
  linarith

/-- Version of Lemma 1 (`lem:safe`) for any valid post-step $k=2$ certificate `cert'`. -/
theorem lemma_safe_valid {N : ℕ} {p p' : Fin N → X} {i : Fin N}
    {cert cert' : NNCertificate N} {ε : ℝ} (hcert : IsValidNNCertificate p i cert)
    (hcert' : IsValidNNCertificate p' i cert') (hstep : ∀ j : Fin N, dist (p j) (p' j) ≤ ε)
    (hsafe : 4 * ε < cert.clearance) : cert'.nn = cert.nn :=
  lemma_safe hcert hstep hsafe hcert'.isNearestNeighbor

/-- Canonical nearest-neighbour preservation under Lemma 1 (`lem:safe`). -/
theorem lemma_safe_canonical {N : ℕ} (hN : 3 ≤ N) {p p' : Fin N → X} {i : Fin N} {ε : ℝ}
    (hstep : ∀ j : Fin N, dist (p j) (p' j) ≤ ε)
    (hsafe : 4 * ε < (canonicalNNCert p i hN).clearance) :
    (canonicalNNCert p' i hN).nn = (canonicalNNCert p i hN).nn :=
  lemma_safe_valid (canonicalNNCert_valid p i hN) (canonicalNNCert_valid p' i hN) hstep hsafe

end Safety

section Tightness

private def tightPreCoord (ε η : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else if k = 1 then 3 * ε
  else if k = 2 then -(3 * ε + η * ε)
  else -(3 * ε + (4 + (k : ℝ)) * ε)

/-- Helper configuration for tightness (`thm:safe`, `main.tex:455-459`) on `ℝ^d` (`d ≥ 1`). -/
private noncomputable def tightPrePoints {d N : ℕ} (hd : 1 ≤ d) (ε η : ℝ) :
    Fin N → EuclideanSpace ℝ (Fin d) :=
  fun j ↦ tightPreCoord ε η j.val • EuclideanSpace.single ⟨0, hd⟩ 1

/-- Post-step configuration for tightness (`thm:safe`, `main.tex:455-459`) on `ℝ^d` (`d ≥ 1`). -/
private noncomputable def tightPostPoints {d N : ℕ} (hd : 1 ≤ d) (ε η : ℝ) :
    Fin N → EuclideanSpace ℝ (Fin d) :=
  let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  fun j ↦
    if j.val = 0 then (-ε) • u
    else if j.val = 1 then (4 * ε) • u
    else if j.val = 2 then (-(2 * ε + η * ε)) • u
    else (-(3 * ε + (4 + (j.val : ℝ)) * ε)) • u

private theorem norm_unit_e0 {d : ℕ} (hd : 1 ≤ d) :
    ‖(EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩

private theorem dist_smul_unit {d : ℕ} (hd : 1 ≤ d) (a b : ℝ) :
    let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    dist (a • u) (b • u) = |a - b| := by
  intro u
  rw [dist_eq_norm, ← sub_smul, norm_smul, norm_unit_e0 hd, mul_one, Real.norm_eq_abs]

private theorem tightPreCoord_injective {ε η : ℝ} (hε : 0 < ε) (hη0 : 0 ≤ η) (hη4 : η < 4) :
    Function.Injective (tightPreCoord ε η) := by
  intro k₁ k₂ h
  rcases k₁ with _ | _ | _ | k₁ <;> rcases k₂ with _ | _ | _ | k₂
  · rfl
  · simp only [tightPreCoord] at h; norm_num at h; linarith
  · simp only [tightPreCoord] at h; norm_num at h; nlinarith
  · simp only [tightPreCoord] at h; norm_num at h
    have hk : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂; nlinarith
  · simp only [tightPreCoord] at h; norm_num at h; linarith
  · rfl
  · simp only [tightPreCoord] at h; norm_num at h; nlinarith
  · simp only [tightPreCoord] at h; norm_num at h
    have hk : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂; nlinarith
  · simp only [tightPreCoord] at h; norm_num at h; nlinarith
  · simp only [tightPreCoord] at h; norm_num at h; nlinarith
  · rfl
  · simp only [tightPreCoord] at h; norm_num at h
    have hk : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
    rcases h with h | h <;> linarith
  · simp only [tightPreCoord] at h; norm_num at h
    have hk : (0 : ℝ) ≤ k₁ := Nat.cast_nonneg k₁; nlinarith
  · simp only [tightPreCoord] at h; norm_num at h
    have hk : (0 : ℝ) ≤ k₁ := Nat.cast_nonneg k₁; nlinarith
  · simp only [tightPreCoord] at h; norm_num at h
    have hk : (0 : ℝ) ≤ k₁ := Nat.cast_nonneg k₁
    rcases h with h | h <;> linarith
  · simp only [tightPreCoord] at h; norm_num at h
    have hnat : k₁ = k₂ := h.resolve_right hε.ne'
    omega

private theorem tightPrePoints_injective {d N : ℕ} (hd : 1 ≤ d) {ε η : ℝ}
    (hε : 0 < ε) (hη0 : 0 ≤ η) (hη4 : η < 4) :
    Function.Injective (tightPrePoints (N := N) hd ε η) := by
  intro j₁ j₂ heq
  have hdist : dist (tightPrePoints (N := N) hd ε η j₁)
      (tightPrePoints (N := N) hd ε η j₂) = 0 := by rw [heq, dist_self]
  dsimp only [tightPrePoints] at hdist
  rw [dist_smul_unit hd, abs_eq_zero, sub_eq_zero] at hdist
  exact Fin.ext (tightPreCoord_injective hε hη0 hη4 hdist)

/-- **Tightness of constant 4 (`thm:safe`, `main.tex:446-460`)**: for every `d ≥ 1`, `N ≥ 3`,
`ε > 0`, and `η ∈ [0, 4)`, there exists an injective configuration `p` with clearance
`c_i = η * ε` and an `ε`-bounded step `p'` after which a former runner-up `k` becomes strictly
closer to `i` than `cert.nn`. -/
theorem theorem_safe_tightness {d N : ℕ} (hd : 1 ≤ d) (hN : 3 ≤ N)
    {ε η : ℝ} (hε : 0 < ε) (hη0 : 0 ≤ η) (hη4 : η < 4) :
    ∃ (p p' : Fin N → EuclideanSpace ℝ (Fin d)) (i k : Fin N) (cert : NNCertificate N),
      Function.Injective p ∧
      IsValidNNCertificate p i cert ∧
      k ≠ i ∧ k ≠ cert.nn ∧ dist (p i) (p k) = cert.d₂ ∧
      (∀ j : Fin N, dist (p j) (p' j) ≤ ε) ∧
      cert.clearance = η * ε ∧
      dist (p' i) (p' k) < dist (p' i) (p' cert.nn) ∧
      IsNearestNeighbor p' i k ∧
      (canonicalNNCert p' i hN).nn = k := by
  let p := tightPrePoints (N := N) hd ε η
  let p' := tightPostPoints (N := N) hd ε η
  let i : Fin N := ⟨0, by omega⟩
  let a : Fin N := ⟨1, by omega⟩
  let k : Fin N := ⟨2, by omega⟩
  let cert : NNCertificate N := ⟨a, 3 * ε, 3 * ε + η * ε⟩
  have hpi : p i = (0 : ℝ) • EuclideanSpace.single ⟨0, hd⟩ 1 := by
    simp [p, tightPrePoints, tightPreCoord, i]
  have hpa : p a = (3 * ε) • EuclideanSpace.single ⟨0, hd⟩ 1 := by
    simp [p, tightPrePoints, tightPreCoord, a]
  have hpk : p k = (-(3 * ε + η * ε)) • EuclideanSpace.single ⟨0, hd⟩ 1 := by
    simp [p, tightPrePoints, tightPreCoord, k]
  have hp'i : p' i = (-ε) • EuclideanSpace.single ⟨0, hd⟩ 1 := by
    simp [p', tightPostPoints, i]
  have hp'a : p' a = (4 * ε) • EuclideanSpace.single ⟨0, hd⟩ 1 := by
    simp [p', tightPostPoints, a]
  have hp'k : p' k = (-(2 * ε + η * ε)) • EuclideanSpace.single ⟨0, hd⟩ 1 := by
    simp [p', tightPostPoints, k]
  have hdist_ia : dist (p i) (p a) = 3 * ε := by
    rw [hpi, hpa, dist_smul_unit hd]
    rw [abs_of_nonpos (by linarith)]
    ring
  have hdist_ik : dist (p i) (p k) = 3 * ε + η * ε := by
    rw [hpi, hpk, dist_smul_unit hd]
    rw [abs_of_nonneg (by nlinarith)]
    ring
  have hdist_other : ∀ j : Fin N, j ≠ i → j ≠ a → j ≠ k →
      3 * ε + η * ε < dist (p i) (p j) := by
    intro j hji hja hjk
    have hj0 : j.val ≠ 0 := fun h ↦ hji (Fin.ext h)
    have hj1 : j.val ≠ 1 := fun h ↦ hja (Fin.ext h)
    have hj2 : j.val ≠ 2 := fun h ↦ hjk (Fin.ext h)
    have hjge3 : (3 : ℝ) ≤ j.val := by exact_mod_cast (by omega : 3 ≤ j.val)
    have hpj : p j = (-(3 * ε + (4 + (j.val : ℝ)) * ε)) • EuclideanSpace.single ⟨0, hd⟩ 1 := by
      simp [p, tightPrePoints, tightPreCoord, hj0, hj1, hj2]
    rw [hpi, hpj, dist_smul_unit hd, abs_of_nonneg (by nlinarith)]
    nlinarith
  have hvalid : IsValidNNCertificate p i cert := by
    refine ⟨Finset.mem_erase.mpr ⟨by simp [cert, a, i], Finset.mem_univ _⟩, ?_, ?_, ?_, ?_⟩
    · exact hdist_ia.symm
    · intro m hm
      have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
      by_cases hma : m = a
      · rw [hma, hdist_ia]
      · by_cases hmk : m = k
        · rw [hmk, hdist_ik]; nlinarith
        · exact (hdist_other m hmi hma hmk).le.trans' (by nlinarith)
    · exact ⟨k, Finset.mem_erase.mpr ⟨by simp [cert, k, a],
        Finset.mem_erase.mpr ⟨by simp [k, i], Finset.mem_univ k⟩⟩, hdist_ik.symm⟩
    · intro m hm
      have hma : m ≠ a := (Finset.mem_erase.mp hm).1
      have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      by_cases hmk : m = k
      · rw [hmk, hdist_ik]
      · exact (hdist_other m hmi hma hmk).le
  have hstep : ∀ j : Fin N, dist (p j) (p' j) ≤ ε := by
    intro j
    by_cases hj0 : j.val = 0
    · have hj : j = i := Fin.ext hj0
      rw [hj, hpi, hp'i, dist_smul_unit hd, abs_of_nonneg (by linarith)]
      linarith
    · by_cases hj1 : j.val = 1
      · have hj : j = a := Fin.ext hj1
        rw [hj, hpa, hp'a, dist_smul_unit hd, abs_of_nonpos (by linarith)]
        linarith
      · by_cases hj2 : j.val = 2
        · have hj : j = k := Fin.ext hj2
          rw [hj, hpk, hp'k, dist_smul_unit hd, abs_of_nonpos (by linarith)]
          linarith
        · have heq : p j = p' j := by
            simp [p, p', tightPrePoints, tightPreCoord, tightPostPoints, hj0, hj1, hj2]
          rw [heq, dist_self]
          exact hε.le
  have hdist'_ia : dist (p' i) (p' a) = 5 * ε := by
    rw [hp'i, hp'a, dist_smul_unit hd, abs_of_nonpos (by linarith)]
    ring
  have hdist'_ik : dist (p' i) (p' k) = ε + η * ε := by
    rw [hp'i, hp'k, dist_smul_unit hd, abs_of_nonneg (by nlinarith)]
    ring
  have hdist'_lt : dist (p' i) (p' k) < dist (p' i) (p' a) := by
    rw [hdist'_ik, hdist'_ia]
    nlinarith
  have hnn' : IsNearestNeighbor p' i k := by
    rw [isNearestNeighbor_iff]
    refine ⟨by simp [k, i], fun m hm ↦ ?_⟩
    by_cases hmk : m = k
    · rw [hmk]
    · by_cases hma : m = a
      · rw [hma]; exact hdist'_lt.le
      · have hm0 : m.val ≠ 0 := fun h ↦ hm (Fin.ext h)
        have hm1 : m.val ≠ 1 := fun h ↦ hma (Fin.ext h)
        have hm2 : m.val ≠ 2 := fun h ↦ hmk (Fin.ext h)
        have hmge3 : (3 : ℝ) ≤ m.val := by exact_mod_cast (by omega : 3 ≤ m.val)
        have hp'm : p' m =
            (-(3 * ε + (4 + (m.val : ℝ)) * ε)) • EuclideanSpace.single ⟨0, hd⟩ 1 := by
          simp [p', tightPostPoints, hm0, hm1, hm2]
        rw [hdist'_ik, hp'i, hp'm, dist_smul_unit hd, abs_of_nonneg (by nlinarith)]
        nlinarith
  have hstrict' : ∀ m : Fin N, m ≠ i → m ≠ k → dist (p' i) (p' k) < dist (p' i) (p' m) := by
    intro m hmi hmk
    by_cases hma : m = a
    · rw [hma]; exact hdist'_lt
    · have hm0 : m.val ≠ 0 := fun h ↦ hmi (Fin.ext h)
      have hm1 : m.val ≠ 1 := fun h ↦ hma (Fin.ext h)
      have hm2 : m.val ≠ 2 := fun h ↦ hmk (Fin.ext h)
      have hmge3 : (3 : ℝ) ≤ m.val := by exact_mod_cast (by omega : 3 ≤ m.val)
      have hp'm : p' m =
          (-(3 * ε + (4 + (m.val : ℝ)) * ε)) • EuclideanSpace.single ⟨0, hd⟩ 1 := by
        simp [p', tightPostPoints, hm0, hm1, hm2]
      rw [hdist'_ik, hp'i, hp'm, dist_smul_unit hd, abs_of_nonneg (by nlinarith)]
      nlinarith
  have hcanon : (canonicalNNCert p' i hN).nn = k := by
    by_contra hne
    obtain ⟨hci, hcmin⟩ :=
      isNearestNeighbor_iff.mp (canonicalNNCert_valid p' i hN).isNearestNeighbor
    have hlt := hstrict' (canonicalNNCert p' i hN).nn hci hne
    have hle : dist (p' i) (p' (canonicalNNCert p' i hN).nn) ≤ dist (p' i) (p' k) :=
      hcmin k (by simp [k, i])
    linarith
  refine ⟨p, p', i, k, cert, tightPrePoints_injective hd hε hη0 hη4, hvalid,
    by simp [k, i], by simp [k, a, cert], hdist_ik, hstep, ?_, hdist'_lt, hnn', hcanon⟩
  rw [show cert.clearance = (3 * ε + η * ε) - 3 * ε from NNCertificate.clearance_mk a _ _]
  ring

/-- **Theorem 1 (`thm:safe`, `main.tex:444-449`)**: validity-radius safety above `4 * ε` together
with sharpness of the constant `4`. -/
theorem theorem_safe {d N : ℕ} (hd : 1 ≤ d) (hN : 3 ≤ N) :
    (∀ {p p' : Fin N → EuclideanSpace ℝ (Fin d)} {i : Fin N} {cert cert' : NNCertificate N}
        {ε : ℝ}, IsValidNNCertificate p i cert → IsValidNNCertificate p' i cert' →
        (∀ j, dist (p j) (p' j) ≤ ε) → 4 * ε < cert.clearance → cert'.nn = cert.nn) ∧
    (∀ {ε η : ℝ}, 0 < ε → 0 ≤ η → η < 4 →
      ∃ (p p' : Fin N → EuclideanSpace ℝ (Fin d)) (i k : Fin N) (cert : NNCertificate N),
        Function.Injective p ∧ IsValidNNCertificate p i cert ∧
        k ≠ i ∧ k ≠ cert.nn ∧ dist (p i) (p k) = cert.d₂ ∧
        (∀ j : Fin N, dist (p j) (p' j) ≤ ε) ∧ cert.clearance = η * ε ∧
        dist (p' i) (p' k) < dist (p' i) (p' cert.nn) ∧ IsNearestNeighbor p' i k) := by
  refine ⟨fun h1 h2 hs hc ↦ lemma_safe_valid h1 h2 hs hc, fun hε hη0 hη4 ↦ ?_⟩
  obtain ⟨p, p', i, k, cert, hinj, hval, hki, hka, hd2, hstep, hclr, hlt, hnn, _⟩ :=
    theorem_safe_tightness (N := N) hd hN hε hη0 hη4
  exact ⟨p, p', i, k, cert, hinj, hval, hki, hka, hd2, hstep, hclr, hlt, hnn⟩

end Tightness

end Papers.arxiv_2606_18314
