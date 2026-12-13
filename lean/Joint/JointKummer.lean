module

public import OAI.NumberTheory.Transcendence.Catalan.Mod109
public import OAI.NumberTheory.Transcendence.Gieseking.Kummer
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Joint

open Complex IntermediateField Polynomial

/-! ## Base-field embedding `Catalan.K0 ≤ Gieseking.K0` -/

theorem zeta3_eq : Catalan.zeta3 = Gieseking.zeta3 := by
  rw [Gieseking.zeta3_eq]
  rfl

theorem hCat_le_Gies : Catalan.K0 ≤ Gieseking.K0 := by
  rw [Catalan.K0, IntermediateField.adjoin_le_iff]
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · exact Gieseking.I_mem_K0
  · rw [zeta3_eq]
    exact Gieseking.zeta3_mem_K0

/-! ## Joint modular witnesses at `p = 2917` and `p = 3889` -/

/-- Mod-2917 arithmetic witness: `ζ₉` (`884`), `ζ₃` (`247`), `2`, and `α_Cat = α(i)` (`1284`)
are cubes in `𝔽₂₉₁₇ˣ`, while `α_Gies = α(ζ₆)` (`683`) is not. -/
theorem mod2917_joint :
    (54 : ZMod 2917) ^ 2 + 1 = 0 ∧
    (884 : ZMod 2917) ^ 9 = 1 ∧
    (884 : ZMod 2917) ^ 3 ≠ 1 ∧
    (247 : ZMod 2917) = (884 : ZMod 2917) ^ 3 ∧
    (1 + 54 * 247 ^ 2 : ZMod 2917) ≠ 0 ∧
    (1284 : ZMod 2917) * (1 + 54 * 247 ^ 2) = 1 + 54 * 247 ∧
    (1 + 884 ^ 8 : ZMod 2917) ≠ 0 ∧
    (683 : ZMod 2917) * (1 + 884 ^ 8) = 1 + 884 ^ 5 ∧
    (884 : ZMod 2917) ^ 972 = 1 ∧
    (2 : ZMod 2917) ^ 972 = 1 ∧
    (1284 : ZMod 2917) ^ 972 = 1 ∧
    (683 : ZMod 2917) ^ 972 ≠ 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_⟩
  · have h9 : (884 : ZMod 2917) ^ 9 = 1 := by decide
    rw [show (972 : ℕ) = 9 * 108 by decide, pow_mul, h9, one_pow]
  · have h12 : (2 : ZMod 2917) ^ 12 = 1179 := by decide
    have h9 : (1179 : ZMod 2917) ^ 9 = 2617 := by decide
    rw [show (972 : ℕ) = 12 * 9 * 9 by decide, pow_mul, pow_mul, h12, h9]
    decide
  · have h12 : (1284 : ZMod 2917) ^ 12 = 1225 := by decide
    have h9 : (1225 : ZMod 2917) ^ 9 = 1742 := by decide
    rw [show (972 : ℕ) = 12 * 9 * 9 by decide, pow_mul, pow_mul, h12, h9]
    decide
  · have h12 : (683 : ZMod 2917) ^ 12 = 785 := by decide
    have h9 : (785 : ZMod 2917) ^ 9 = 1998 := by decide
    rw [show (972 : ℕ) = 12 * 9 * 9 by decide, pow_mul, pow_mul, h12, h9]
    decide

/-- Mod-3889 arithmetic witness: `ζ₉` (`238`), `ζ₃` (`1998`), `2`, and `α_Gies = α(ζ₆)` (`3784`)
are cubes in `𝔽₃₈₈₉ˣ`, while `α_Cat = α(i)` (`1756`) is not. -/
theorem mod3889_joint :
    (454 : ZMod 3889) ^ 2 + 1 = 0 ∧
    (238 : ZMod 3889) ^ 9 = 1 ∧
    (238 : ZMod 3889) ^ 3 ≠ 1 ∧
    (1998 : ZMod 3889) = (238 : ZMod 3889) ^ 3 ∧
    (1 + 454 * 1998 ^ 2 : ZMod 3889) ≠ 0 ∧
    (1756 : ZMod 3889) * (1 + 454 * 1998 ^ 2) = 1 + 454 * 1998 ∧
    (1 + 238 ^ 8 : ZMod 3889) ≠ 0 ∧
    (3784 : ZMod 3889) * (1 + 238 ^ 8) = 1 + 238 ^ 5 ∧
    (238 : ZMod 3889) ^ 1296 = 1 ∧
    (2 : ZMod 3889) ^ 1296 = 1 ∧
    (3784 : ZMod 3889) ^ 1296 = 1 ∧
    (1756 : ZMod 3889) ^ 1296 ≠ 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_⟩
  · have h9 : (238 : ZMod 3889) ^ 9 = 1 := by decide
    rw [show (1296 : ℕ) = 9 * 144 by decide, pow_mul, h9, one_pow]
  · have h16 : (2 : ZMod 3889) ^ 16 = 3312 := by decide
    have h9 : (3312 : ZMod 3889) ^ 9 = 2585 := by decide
    rw [show (1296 : ℕ) = 16 * 9 * 9 by decide, pow_mul, pow_mul, h16, h9]
    decide
  · have h16 : (3784 : ZMod 3889) ^ 16 = 3203 := by decide
    have h9 : (3203 : ZMod 3889) ^ 9 = 1890 := by decide
    rw [show (1296 : ℕ) = 16 * 9 * 9 by decide, pow_mul, pow_mul, h16, h9]
    decide
  · have h16 : (1756 : ZMod 3889) ^ 16 = 1828 := by decide
    have h9 : (1828 : ZMod 3889) ^ 9 = 2056 := by decide
    rw [show (1296 : ℕ) = 16 * 9 * 9 by decide, pow_mul, pow_mul, h16, h9]
    decide

/-! ## `R_int` integrality, `redMod` evaluations, and joint non-cubicity -/

private lemma alphaI_mem_R_int : Catalan.alphaI ∈ Gieseking.R_int := by
  rw [Catalan.alphaI_eq_unit, zeta3_eq]
  exact Gieseking.R_int.mul_mem
    (Gieseking.R_int.neg_mem
      (Gieseking.R_int.add_mem (natCast_mem Gieseking.R_int 2)
        (Gieseking.R_int.mul_mem Gieseking.I_mem_R_int
          (Gieseking.R_int.sub_mem Gieseking.zeta3_mem_R_int
            (Gieseking.R_int.pow_mem Gieseking.zeta3_mem_R_int 2)))))
    Gieseking.zeta3_mem_R_int

private lemma isIntegral_of_mem_R_int {x : ℂ} (hx : x ∈ Gieseking.R_int) : IsIntegral ℤ x := by
  have hI : IsIntegral ℤ I := ⟨X ^ 2 + 1, by monicity!, by simp [I_sq]⟩
  have hZ : IsIntegral ℤ Gieseking.zeta9 :=
    ⟨X ^ 9 - 1, by monicity!, by simp [Gieseking.zeta9_pow_nine]⟩
  have hle : Gieseking.R_int ≤ (integralClosure ℤ ℂ).toSubring := by
    rw [Gieseking.R_int, Subring.closure_le]
    intro z hz
    rcases hz with rfl | rfl
    · exact hI
    · exact hZ
  exact hle hx

private lemma isIntegral_of_pow_three {x b : ℂ} (hb : b ∈ Gieseking.R_int) (h : x ^ 3 = b) :
    IsIntegral ℤ x :=
  IsIntegral.of_pow (by decide) (h ▸ isIntegral_of_mem_R_int hb)

private lemma redMod_I (p : ℕ) [NeZero p] (ip zp : ZMod p) (hi : ip ^ 2 + 1 = 0)
    (hz : zp ^ 6 + zp ^ 3 + 1 = 0) :
    Gieseking.redMod p ip zp hi hz ⟨I, Gieseking.I_mem_R_int⟩ = ip := by
  let ci : Fin 2 → Fin 6 → ℤ := fun a b => if a = 1 ∧ b = 0 then 1 else 0
  have hci : Gieseking.intCoords ⟨I, Gieseking.I_mem_R_int⟩ = ci :=
    Gieseking.intCoords_eq_of _ ci (by
      change I = _
      simp [Gieseking.evalA, ci, Fin.sum_univ_two, Fin.sum_univ_six])
  change Gieseking.evalA (ZMod p) ip zp (Gieseking.intCoords ⟨I, Gieseking.I_mem_R_int⟩) = ip
  rw [hci]
  simp [Gieseking.evalA, ci, Fin.sum_univ_two, Fin.sum_univ_six]

private lemma redMod_zeta9 (p : ℕ) [NeZero p] (ip zp : ZMod p) (hi : ip ^ 2 + 1 = 0)
    (hz : zp ^ 6 + zp ^ 3 + 1 = 0) :
    Gieseking.redMod p ip zp hi hz ⟨Gieseking.zeta9, Gieseking.zeta9_mem_R_int⟩ = zp := by
  let cz : Fin 2 → Fin 6 → ℤ := fun a b => if a = 0 ∧ b = 1 then 1 else 0
  have hcz : Gieseking.intCoords ⟨Gieseking.zeta9, Gieseking.zeta9_mem_R_int⟩ = cz :=
    Gieseking.intCoords_eq_of _ cz (by
      change Gieseking.zeta9 = _
      simp [Gieseking.evalA, cz, Fin.sum_univ_two, Fin.sum_univ_six])
  change Gieseking.evalA (ZMod p) ip zp
    (Gieseking.intCoords ⟨Gieseking.zeta9, Gieseking.zeta9_mem_R_int⟩) = zp
  rw [hcz]
  simp [Gieseking.evalA, cz, Fin.sum_univ_two, Fin.sum_univ_six]

private lemma redMod_zeta3 (p : ℕ) [NeZero p] (ip zp : ZMod p) (hi : ip ^ 2 + 1 = 0)
    (hz : zp ^ 6 + zp ^ 3 + 1 = 0) :
    Gieseking.redMod p ip zp hi hz ⟨Gieseking.zeta3, Gieseking.zeta3_mem_R_int⟩ = zp ^ 3 := by
  have hz3 : (⟨Gieseking.zeta3, Gieseking.zeta3_mem_R_int⟩ : Gieseking.R_int) =
      ⟨Gieseking.zeta9, Gieseking.zeta9_mem_R_int⟩ ^ 3 := by
    ext; rfl
  rw [hz3, map_pow, redMod_zeta9]

private lemma redMod_ofNat (p : ℕ) [NeZero p] (ip zp : ZMod p) (hi : ip ^ 2 + 1 = 0)
    (hz : zp ^ 6 + zp ^ 3 + 1 = 0) (n : ℕ) :
    Gieseking.redMod p ip zp hi hz ⟨(n : ℂ), natCast_mem Gieseking.R_int n⟩ = n := by
  let cn : Fin 2 → Fin 6 → ℤ := fun a b => if a = 0 ∧ b = 0 then (n : ℤ) else 0
  have hcn : Gieseking.intCoords ⟨(n : ℂ), natCast_mem Gieseking.R_int n⟩ = cn :=
    Gieseking.intCoords_eq_of _ cn (by
      change (n : ℂ) = _
      simp [Gieseking.evalA, cn, Fin.sum_univ_two, Fin.sum_univ_six])
  change Gieseking.evalA (ZMod p) ip zp
    (Gieseking.intCoords ⟨(n : ℂ), natCast_mem Gieseking.R_int n⟩) = n
  rw [hcn]
  simp [Gieseking.evalA, cn, Fin.sum_univ_two, Fin.sum_univ_six]

private lemma redMod_alphaY (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] (ip zp aGies : ZMod p)
    (hi : ip ^ 2 + 1 = 0) (hz : zp ^ 6 + zp ^ 3 + 1 = 0)
    (hden : 1 + zp ^ 8 ≠ 0) (ha : aGies * (1 + zp ^ 8) = 1 + zp ^ 5) :
    Gieseking.redMod p ip zp hi hz ⟨Gieseking.alphaY, Gieseking.alphaY_mem_R_int⟩ = aGies := by
  let φ := Gieseking.redMod p ip zp hi hz
  have hmul_R :
      (⟨Gieseking.alphaY, Gieseking.alphaY_mem_R_int⟩ : Gieseking.R_int) *
          (1 + ⟨Gieseking.zeta9, Gieseking.zeta9_mem_R_int⟩ ^ 8) =
        1 + ⟨Gieseking.zeta9, Gieseking.zeta9_mem_R_int⟩ ^ 5 := by
    ext
    simp only [Subring.coe_mul, Subring.coe_add, Subring.coe_one, Subring.coe_pow]
    rw [Gieseking.alphaY_eq, div_mul_cancel₀ _ Gieseking.one_add_zeta9_pow_eight_ne_zero]
  have hmap := congrArg φ hmul_R
  simp only [map_mul, map_add, map_one, map_pow] at hmap
  rw [redMod_zeta9] at hmap
  exact mul_right_cancel₀ hden (hmap.trans ha.symm)

private lemma redMod_alphaI (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] (ip zp z3 aCat : ZMod p)
    (hi : ip ^ 2 + 1 = 0) (hz : zp ^ 6 + zp ^ 3 + 1 = 0) (hz3 : z3 = zp ^ 3)
    (hden : 1 + ip * z3 ^ 2 ≠ 0) (ha : aCat * (1 + ip * z3 ^ 2) = 1 + ip * z3) :
    Gieseking.redMod p ip zp hi hz ⟨Catalan.alphaI, alphaI_mem_R_int⟩ = aCat := by
  let φ := Gieseking.redMod p ip zp hi hz
  have hmul_R :
      (⟨Catalan.alphaI, alphaI_mem_R_int⟩ : Gieseking.R_int) *
          (1 + ⟨I, Gieseking.I_mem_R_int⟩ * ⟨Gieseking.zeta3, Gieseking.zeta3_mem_R_int⟩ ^ 2) =
        1 + ⟨I, Gieseking.I_mem_R_int⟩ * ⟨Gieseking.zeta3, Gieseking.zeta3_mem_R_int⟩ := by
    ext
    simp only [Subring.coe_mul, Subring.coe_add, Subring.coe_one, Subring.coe_pow]
    rw [← zeta3_eq]
    exact div_mul_cancel₀ _ Catalan.one_add_I_zeta3_sq_ne_zero
  have hmap := congrArg φ hmul_R
  simp only [map_mul, map_add, map_one, map_pow] at hmap
  rw [redMod_I, redMod_zeta3, ← hz3] at hmap
  exact mul_right_cancel₀ hden (hmap.trans ha.symm)

theorem not_cube_alphaGies_mul_K0 (j m n : ℕ) :
    ¬ ∃ u ∈ Gieseking.K0,
      u ^ 3 = Gieseking.alphaY * Catalan.alphaI ^ j * 2 ^ m * Gieseking.zeta9 ^ n := by
  have hz9_min : (884 : ZMod 2917) ^ 6 + (884 : ZMod 2917) ^ 3 + 1 = 0 := by decide
  have h5832_683_ne : (5832 : ZMod 2917) * 683 ≠ 0 := by decide
  have h1284_ne : (1284 : ZMod 2917) ≠ 0 := by decide
  have h2_ne : (2 : ZMod 2917) ≠ 0 := by decide
  have h884_ne : (884 : ZMod 2917) ≠ 0 := by decide
  have h5832_eq : (5832 : ZMod 2917) = (18 : ZMod 2917) ^ 3 := by decide
  have h18_ne : (18 : ZMod 2917) ≠ 0 := by decide
  rintro ⟨u, huK0, hu3⟩
  have hb_R : Gieseking.alphaY * Catalan.alphaI ^ j * 2 ^ m * Gieseking.zeta9 ^ n ∈
      Gieseking.R_int :=
    Gieseking.R_int.mul_mem
      (Gieseking.R_int.mul_mem
        (Gieseking.R_int.mul_mem Gieseking.alphaY_mem_R_int
          (Gieseking.R_int.pow_mem alphaI_mem_R_int j))
        (Gieseking.R_int.pow_mem (natCast_mem Gieseking.R_int 2) m))
      (Gieseking.R_int.pow_mem Gieseking.zeta9_mem_R_int n)
  have h18 : 18 * u ∈ Gieseking.R_int :=
    Gieseking.eighteen_mul_mem_R_int huK0 (isIntegral_of_pow_three hb_R hu3)
  have hfact : Fact (Nat.Prime 2917) := ⟨by norm_num⟩
  obtain ⟨hi, _, _, hz3, hdenI, haI, hdenY, haY, hz9_pow, h2_pow, haI_pow, haY_pow⟩ :=
    mod2917_joint
  let φ := Gieseking.redMod 2917 54 884 hi hz9_min
  have h_eq_R : (⟨18 * u, h18⟩ : Gieseking.R_int) ^ 3 =
      ⟨((5832 : ℕ) : ℂ), natCast_mem Gieseking.R_int 5832⟩ *
        ⟨Gieseking.alphaY, Gieseking.alphaY_mem_R_int⟩ *
        ⟨Catalan.alphaI, alphaI_mem_R_int⟩ ^ j *
        ⟨((2 : ℕ) : ℂ), natCast_mem Gieseking.R_int 2⟩ ^ m *
        ⟨Gieseking.zeta9, Gieseking.zeta9_mem_R_int⟩ ^ n := by
    ext
    simp only [Subring.coe_mul, Subring.coe_pow]
    push_cast
    calc (18 * u) ^ 3 = 5832 * u ^ 3 := by ring
      _ = 5832 * (Gieseking.alphaY * Catalan.alphaI ^ j * 2 ^ m * Gieseking.zeta9 ^ n) := by
          rw [hu3]
      _ = 5832 * Gieseking.alphaY * Catalan.alphaI ^ j * 2 ^ m * Gieseking.zeta9 ^ n := by ring
  have hmap := congrArg φ h_eq_R
  have hαY : φ ⟨Gieseking.alphaY, Gieseking.alphaY_mem_R_int⟩ = 683 :=
    redMod_alphaY 2917 54 884 683 hi hz9_min hdenY haY
  have hαI : φ ⟨Catalan.alphaI, alphaI_mem_R_int⟩ = 1284 :=
    redMod_alphaI 2917 54 884 247 1284 hi hz9_min hz3 hdenI haI
  simp only [map_mul, map_pow] at hmap
  rw [redMod_ofNat, redMod_ofNat, redMod_zeta9, hαY, hαI] at hmap
  let x := φ ⟨18 * u, h18⟩
  by_cases hx0 : x = 0
  · have hzero : (0 : ZMod 2917) =
        (5832 : ZMod 2917) * 683 * 1284 ^ j * 2 ^ m * 884 ^ n := by
      simpa [x, hx0] using hmap
    have hrhs_ne : (5832 : ZMod 2917) * 683 * 1284 ^ j * 2 ^ m * 884 ^ n ≠ 0 :=
      mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero h5832_683_ne (pow_ne_zero j h1284_ne))
          (pow_ne_zero m h2_ne))
        (pow_ne_zero n h884_ne)
    exact hrhs_ne hzero.symm
  · have h972 := congrArg (· ^ 972) hmap
    have hlhs : (x ^ 3) ^ 972 = 1 := by
      rw [← pow_mul, show 3 * 972 = 2917 - 1 by decide]
      exact @ZMod.pow_card_sub_one_eq_one 2917 hfact x hx0
    have h5832 : (5832 : ZMod 2917) ^ 972 = 1 := by
      rw [h5832_eq, ← pow_mul, show 3 * 972 = 2917 - 1 by decide]
      exact @ZMod.pow_card_sub_one_eq_one 2917 hfact 18 h18_ne
    have hrhs : ((5832 : ZMod 2917) * 683 * 1284 ^ j * 2 ^ m * 884 ^ n) ^ 972 =
        (683 : ZMod 2917) ^ 972 := by
      simp_rw [mul_pow]
      rw [h5832, one_mul, ← pow_mul, mul_comm j 972, pow_mul, haI_pow, one_pow, mul_one,
        ← pow_mul, mul_comm m 972, pow_mul, h2_pow, one_pow, mul_one,
        ← pow_mul, mul_comm n 972, pow_mul, hz9_pow, one_pow, mul_one]
    change (x ^ 3) ^ 972 = ((5832 : ZMod 2917) * 683 * 1284 ^ j * 2 ^ m * 884 ^ n) ^ 972 at h972
    rw [hlhs, hrhs] at h972
    exact haY_pow h972.symm

theorem not_cube_alphaCat_mul_K0 (j m n : ℕ) :
    ¬ ∃ u ∈ Gieseking.K0,
      u ^ 3 = Catalan.alphaI * Gieseking.alphaY ^ j * 2 ^ m * Gieseking.zeta9 ^ n := by
  have hz9_min : (238 : ZMod 3889) ^ 6 + (238 : ZMod 3889) ^ 3 + 1 = 0 := by decide
  have h5832_1756_ne : (5832 : ZMod 3889) * 1756 ≠ 0 := by decide
  have h3784_ne : (3784 : ZMod 3889) ≠ 0 := by decide
  have h2_ne : (2 : ZMod 3889) ≠ 0 := by decide
  have h238_ne : (238 : ZMod 3889) ≠ 0 := by decide
  have h5832_eq : (5832 : ZMod 3889) = (18 : ZMod 3889) ^ 3 := by decide
  have h18_ne : (18 : ZMod 3889) ≠ 0 := by decide
  rintro ⟨u, huK0, hu3⟩
  have hb_R : Catalan.alphaI * Gieseking.alphaY ^ j * 2 ^ m * Gieseking.zeta9 ^ n ∈
      Gieseking.R_int :=
    Gieseking.R_int.mul_mem
      (Gieseking.R_int.mul_mem
        (Gieseking.R_int.mul_mem alphaI_mem_R_int
          (Gieseking.R_int.pow_mem Gieseking.alphaY_mem_R_int j))
        (Gieseking.R_int.pow_mem (natCast_mem Gieseking.R_int 2) m))
      (Gieseking.R_int.pow_mem Gieseking.zeta9_mem_R_int n)
  have h18 : 18 * u ∈ Gieseking.R_int :=
    Gieseking.eighteen_mul_mem_R_int huK0 (isIntegral_of_pow_three hb_R hu3)
  have hfact : Fact (Nat.Prime 3889) := ⟨by norm_num⟩
  obtain ⟨hi, _, _, hz3, hdenI, haI, hdenY, haY, hz9_pow, h2_pow, haY_pow, haI_pow⟩ :=
    mod3889_joint
  let φ := Gieseking.redMod 3889 454 238 hi hz9_min
  have h_eq_R : (⟨18 * u, h18⟩ : Gieseking.R_int) ^ 3 =
      ⟨((5832 : ℕ) : ℂ), natCast_mem Gieseking.R_int 5832⟩ *
        ⟨Catalan.alphaI, alphaI_mem_R_int⟩ *
        ⟨Gieseking.alphaY, Gieseking.alphaY_mem_R_int⟩ ^ j *
        ⟨((2 : ℕ) : ℂ), natCast_mem Gieseking.R_int 2⟩ ^ m *
        ⟨Gieseking.zeta9, Gieseking.zeta9_mem_R_int⟩ ^ n := by
    ext
    simp only [Subring.coe_mul, Subring.coe_pow]
    push_cast
    calc (18 * u) ^ 3 = 5832 * u ^ 3 := by ring
      _ = 5832 * (Catalan.alphaI * Gieseking.alphaY ^ j * 2 ^ m * Gieseking.zeta9 ^ n) := by
          rw [hu3]
      _ = 5832 * Catalan.alphaI * Gieseking.alphaY ^ j * 2 ^ m * Gieseking.zeta9 ^ n := by ring
  have hmap := congrArg φ h_eq_R
  have hαI : φ ⟨Catalan.alphaI, alphaI_mem_R_int⟩ = 1756 :=
    redMod_alphaI 3889 454 238 1998 1756 hi hz9_min hz3 hdenI haI
  have hαY : φ ⟨Gieseking.alphaY, Gieseking.alphaY_mem_R_int⟩ = 3784 :=
    redMod_alphaY 3889 454 238 3784 hi hz9_min hdenY haY
  simp only [map_mul, map_pow] at hmap
  rw [redMod_ofNat, redMod_ofNat, redMod_zeta9, hαI, hαY] at hmap
  let x := φ ⟨18 * u, h18⟩
  by_cases hx0 : x = 0
  · have hzero : (0 : ZMod 3889) =
        (5832 : ZMod 3889) * 1756 * 3784 ^ j * 2 ^ m * 238 ^ n := by
      simpa [x, hx0] using hmap
    have hrhs_ne : (5832 : ZMod 3889) * 1756 * 3784 ^ j * 2 ^ m * 238 ^ n ≠ 0 :=
      mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero h5832_1756_ne (pow_ne_zero j h3784_ne))
          (pow_ne_zero m h2_ne))
        (pow_ne_zero n h238_ne)
    exact hrhs_ne hzero.symm
  · have h1296 := congrArg (· ^ 1296) hmap
    have hlhs : (x ^ 3) ^ 1296 = 1 := by
      rw [← pow_mul, show 3 * 1296 = 3889 - 1 by decide]
      exact @ZMod.pow_card_sub_one_eq_one 3889 hfact x hx0
    have h5832 : (5832 : ZMod 3889) ^ 1296 = 1 := by
      rw [h5832_eq, ← pow_mul, show 3 * 1296 = 3889 - 1 by decide]
      exact @ZMod.pow_card_sub_one_eq_one 3889 hfact 18 h18_ne
    have hrhs : ((5832 : ZMod 3889) * 1756 * 3784 ^ j * 2 ^ m * 238 ^ n) ^ 1296 =
        (1756 : ZMod 3889) ^ 1296 := by
      simp_rw [mul_pow]
      rw [h5832, one_mul, ← pow_mul, mul_comm j 1296, pow_mul, haY_pow, one_pow, mul_one,
        ← pow_mul, mul_comm m 1296, pow_mul, h2_pow, one_pow, mul_one,
        ← pow_mul, mul_comm n 1296, pow_mul, hz9_pow, one_pow, mul_one]
    change (x ^ 3) ^ 1296 = ((5832 : ZMod 3889) * 1756 * 3784 ^ j * 2 ^ m * 238 ^ n) ^ 1296 at h1296
    rw [hlhs, hrhs] at h1296
    exact haI_pow h1296.symm

/-! ## Automatic fixing of `(1 - i)^{1/3^n}` from `K0`, `μ_{3^∞}`, and `2^{1/3^∞}` -/

theorem sigma_fixes_one_sub_I_pow_roots (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hK0 : ∀ x ∈ Gieseking.K0, σ x = x)
    (hμ : ∀ (n : ℕ) (ζ : ℂ), ζ ^ (3 ^ n) = 1 → σ ζ = ζ)
    (hr2 : ∀ (n : ℕ) (r : ℂ), r ^ (3 ^ n) = 2 → σ r = r) :
    ∀ (n : ℕ) (w : ℂ), w ^ (3 ^ n) = 1 - Complex.I → σ w = w := by
  intro n w hw
  obtain ⟨r2, hr2_root⟩ := IsAlgClosed.exists_root (X ^ (3 ^ n) - C (2 : ℂ) : ℂ[X]) (by
    have hdeg : (X ^ (3 ^ n) - C (2 : ℂ) : ℂ[X]).degree = (3 ^ n : ℕ) := by
      have : (3 ^ n : ℕ) ≠ 0 := pow_ne_zero n (by decide)
      compute_degree!
    rw [hdeg]
    exact_mod_cast (pow_pos (by decide : 0 < 3) n).ne')
  have hr2_pow : r2 ^ (3 ^ n) = 2 := by simpa [IsRoot.def, sub_eq_zero] using hr2_root
  let c : ℂ := (-1 : ℂ) ^ n * (-I)
  have hc_pow_all : ∀ k : ℕ, ((-1 : ℂ) ^ k * (-I)) ^ (3 ^ k) = -I := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (3 ^ (k + 1) : ℕ) = 3 * 3 ^ k by rw [pow_succ'], pow_mul]
      have hstep : ((-1 : ℂ) ^ (k + 1) * (-I)) ^ 3 = (-1 : ℂ) ^ k * (-I) := by
        have hi3 : (-I) ^ 3 = I := by
          calc (-I) ^ 3 = -(I * I ^ 2) := by ring
            _ = I := by rw [I_sq]; ring
        have hm1_3 : ((-1 : ℂ) ^ (k + 1)) ^ 3 = (-1 : ℂ) ^ (k + 1) := by
          rcases Nat.even_or_odd (k + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
          · rw [hm]; simp
          · rw [hm]; simp [pow_add]; norm_num
        calc ((-1 : ℂ) ^ (k + 1) * (-I)) ^ 3
            = ((-1 : ℂ) ^ (k + 1)) ^ 3 * (-I) ^ 3 := by ring
          _ = (-1 : ℂ) ^ (k + 1) * I := by rw [hm1_3, hi3]
          _ = (-1 : ℂ) ^ k * (-I) := by rw [pow_succ']; ring
      rw [hstep, ih]
  have hc_pow : c ^ (3 ^ n) = -I := hc_pow_all n
  have hc_K0 : c ∈ Gieseking.K0 :=
    Gieseking.K0.mul_mem
      (Gieseking.K0.pow_mem (Gieseking.K0.neg_mem Gieseking.K0.one_mem) n)
      (Gieseking.K0.neg_mem Gieseking.I_mem_K0)
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, zero_pow (pow_ne_zero n (by decide))] at hc_pow
    exact neg_ne_zero.mpr Complex.I_ne_zero hc_pow.symm
  have hr2_ne : r2 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (pow_ne_zero n (by decide))] at hr2_pow
    norm_num at hr2_pow
  have h1mI_sq : (1 - I) ^ 2 = 2 * (-I) := by
    calc (1 - I) ^ 2 = 1 - 2 * I + I ^ 2 := by ring
      _ = 2 * (-I) := by rw [I_sq]; ring
  let ζ : ℂ := w ^ 2 / (r2 * c)
  have hζ_pow : ζ ^ (3 ^ n) = 1 := by
    dsimp [ζ]
    rw [div_pow, ← pow_mul, mul_comm 2 (3 ^ n), pow_mul, hw, mul_pow, hr2_pow, hc_pow, h1mI_sq,
      div_self (mul_ne_zero (by norm_num) (neg_ne_zero.mpr Complex.I_ne_zero))]
  have hw2_eq : w ^ 2 = ζ * (r2 * c) := (div_mul_cancel₀ (w ^ 2) (mul_ne_zero hr2_ne hc_ne)).symm
  have hσ_w2 : σ (w ^ 2) = w ^ 2 := by
    rw [hw2_eq, map_mul, map_mul, hμ n ζ hζ_pow, hr2 n r2 hr2_pow, hK0 c hc_K0]
  have hodd_all : ∀ k : ℕ, 3 ^ k % 2 = 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
  have hodd : 3 ^ n % 2 = 1 := hodd_all n
  let m : ℕ := (3 ^ n + 1) / 2
  have hm : 2 * m = 3 ^ n + 1 := by dsimp [m]; omega
  have h1mI_K0 : 1 - I ∈ Gieseking.K0 :=
    Gieseking.K0.sub_mem Gieseking.K0.one_mem Gieseking.I_mem_K0
  have h1mI_ne : 1 - I ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
  have hrel : (1 - I) * w = (w ^ 2) ^ m := by
    calc (1 - I) * w = w ^ (3 ^ n) * w := by rw [hw]
      _ = w ^ (3 ^ n + 1) := (pow_succ w (3 ^ n)).symm
      _ = w ^ (2 * m) := by rw [hm]
      _ = (w ^ 2) ^ m := pow_mul w 2 m
  have hσ_rel : (1 - I) * σ w = (1 - I) * w := by
    calc (1 - I) * σ w = σ (1 - I) * σ w := by rw [hK0 (1 - I) h1mI_K0]
      _ = σ ((1 - I) * w) := (map_mul σ (1 - I) w).symm
      _ = σ ((w ^ 2) ^ m) := by rw [hrel]
      _ = (σ (w ^ 2)) ^ m := map_pow σ (w ^ 2) m
      _ = (w ^ 2) ^ m := by rw [hσ_w2]
      _ = (1 - I) * w := hrel.symm
  exact mul_left_cancel₀ h1mI_ne hσ_rel

/-! ## Joint Kummer-independent Galois automorphisms `exists_joint_gal_1` and `exists_joint_gal_2` -/

private lemma mem_adjoin_simple_of_mem {K : IntermediateField ℚ ℂ} {a x : ℂ} (hx : x ∈ K) :
    x ∈ K⟮a⟯ :=
  IntermediateField.algebraMap_mem K⟮a⟯ ⟨x, hx⟩

private def adjoinTower (K₀ : IntermediateField ℚ ℂ) (α : ℕ → ℂ) : ℕ → IntermediateField ℚ ℂ
  | 0 => K₀
  | k + 1 => ((adjoinTower K₀ α k)⟮α (k + 1)⟯).restrictScalars ℚ

private lemma exists_joint_gal_aux
    {aFix aMove : ℂ}
    (haFix_mem : aFix ∈ Gieseking.K0) (haFix_ne : aFix ≠ 0)
    (haMove_mem : aMove ∈ Gieseking.K0) (haMove_ne : aMove ≠ 0)
    (hno : ∀ j m n : ℕ, ¬ ∃ u ∈ Gieseking.K0,
      u ^ 3 = aMove * aFix ^ j * 2 ^ m * Gieseking.zeta9 ^ n) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
      (∀ x ∈ Gieseking.K0, σ x = x) ∧
      (∀ (n : ℕ) (ζ : ℂ), ζ ^ (3 ^ n) = 1 → σ ζ = ζ) ∧
      (∀ (n : ℕ) (w : ℂ), w ^ (3 ^ n) = 2 → σ w = w) ∧
      (∀ (n : ℕ) (w : ℂ), w ^ (3 ^ n) = 1 - Complex.I → σ w = w) ∧
      (∀ w : ℂ, w ^ 3 = aFix → σ w = w) ∧
      (∀ w : ℂ, w ^ 3 = aMove → σ w ≠ w) := by
  let α : ℕ → ℂ := fun k => Complex.exp (2 * Real.pi * I / ((3 ^ (k + 2) : ℕ) : ℂ))
  have hα0 : α 0 = Gieseking.zeta9 := rfl
  have hα_step : ∀ k, α (k + 1) ^ 3 = α k := by
    intro k
    dsimp [α]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    rw [pow_succ']
    have h3 : (3 : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) (by norm_num)
    field_simp [h3]
  let F : ℕ → IntermediateField ℚ ℂ := adjoinTower Gieseking.K0 α
  have hF0 : F 0 = Gieseking.K0 := rfl
  have hF_step : ∀ k, F (k + 1) = ((F k)⟮α (k + 1)⟯).restrictScalars ℚ := fun _ => rfl
  have hno_α0 : ∀ c ∈ F 0, c ^ 3 ≠ α 0 := by rw [hF0, hα0]; exact Gieseking.not_cube_zeta9_K0
  have hζ_F0 : Gieseking.zeta3 ∈ F 0 := Gieseking.zeta3_mem_K0
  have hα0_F0 : α 0 ∈ F 0 := by rw [hF0, hα0]; exact Gieseking.zeta9_mem_K0
  obtain ⟨_, hdesc1⟩ := Gieseking.norm_cube_tower F α hζ_F0 hα0_F0
    (by rw [hα0]; intro h; have h9 := Gieseking.zeta9_pow_nine; rw [h] at h9; norm_num at h9)
    hno_α0 hα_step hF_step
  let Finf : IntermediateField ℚ ℂ := ⨆ k, F k
  have hF_le_Finf : ∀ k, F k ≤ Finf := fun k => le_iSup F k
  have hmonoF : Monotone F := by
    intro a b hab
    induction b with
    | zero => rw [Nat.le_zero.mp hab]
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt)).trans
          (fun x hx => mem_adjoin_simple_of_mem hx)
  have hmem_Finf : ∀ x ∈ Finf, ∃ k, x ∈ F k := by
    intro x hx
    rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hmonoF.directed_le] at hx
    simpa using hx
  have h2_Finf : (2 : ℂ) ∈ Finf := hF_le_Finf 0 (IntermediateField.natCast_mem Gieseking.K0 2)
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have hno_2 : ∀ c ∈ Finf, c ^ 3 ≠ 2 := by
    intro c hc hcube
    obtain ⟨k, hck⟩ := hmem_Finf c hc
    obtain ⟨r, d, hd0, hbd⟩ :=
      hdesc1 k (IntermediateField.natCast_mem Gieseking.K0 2) h2_ne c hck hcube
    rw [hF0] at hd0
    rw [hα0] at hbd
    exact Gieseking.not_cube_two_mul_K0 r d hd0 hbd.symm
  have hex_root : ∀ a : ℂ, ∃ b : ℂ, b ^ 3 = a := fun a => by
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (X ^ 3 - C a : ℂ[X]) (by
      have : (X ^ 3 - C a : ℂ[X]).degree = 3 := by compute_degree!
      rw [this]; decide)
    exact ⟨b, by simpa [IsRoot.def, sub_eq_zero] using hb⟩
  let β : ℕ → ℂ := fun k => Nat.recOn k (2 : ℂ) (fun _ b => (hex_root b).choose)
  have hβ0 : β 0 = 2 := rfl
  have hβ_step : ∀ k, β (k + 1) ^ 3 = β k := fun k => (hex_root (β k)).choose_spec
  let G : ℕ → IntermediateField ℚ ℂ := adjoinTower Finf β
  have hG0 : G 0 = Finf := rfl
  have hG_step : ∀ k, G (k + 1) = ((G k)⟮β (k + 1)⟯).restrictScalars ℚ := fun _ => rfl
  obtain ⟨_, hdesc2⟩ := Gieseking.norm_cube_tower G β (hF_le_Finf 0 Gieseking.zeta3_mem_K0)
    h2_Finf h2_ne hno_2 hβ_step hG_step
  let Minf : IntermediateField ℚ ℂ := ⨆ k, G k
  have hG_le_Minf : ∀ k, G k ≤ Minf := fun k => le_iSup G k
  have hmonoG : Monotone G := by
    intro a b hab
    induction b with
    | zero => rw [Nat.le_zero.mp hab]
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt)).trans
          (fun x hx => mem_adjoin_simple_of_mem hx)
  have hmem_Minf : ∀ x ∈ Minf, ∃ k, x ∈ G k := by
    intro x hx
    rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hmonoG.directed_le] at hx
    simpa using hx
  have hstep_qbar : ∀ {K : IntermediateField ℚ ℂ}, K ≤ qbar → ∀ {a : ℂ}, a ∈ qbar →
      (K⟮a⟯).restrictScalars ℚ ≤ qbar := by
    intro K hK a ha x hx
    let SK : Subalgebra K ℂ := {
      carrier := (qbar : Set ℂ)
      mul_mem' := qbar.mul_mem
      add_mem' := qbar.add_mem
      zero_mem' := qbar.zero_mem
      algebraMap_mem' := fun ⟨c, hc⟩ => hK hc
    }
    let qbarK : IntermediateField K ℂ := {
      SK with
      inv_mem' := fun _ hz => qbar.inv_mem hz
    }
    have hle : K⟮a⟯ ≤ qbarK :=
      IntermediateField.adjoin_le_iff.mpr (by intro z hz; subst hz; exact ha)
    exact hle hx
  have hFinf_qbar : Finf ≤ qbar := by
    refine iSup_le fun k => ?_
    induction k with
    | zero => exact le_algebraicClosure ℚ ℂ Gieseking.K0
    | succ m ih =>
      refine hstep_qbar ih ?_
      have hα_pow : α (m + 1) ^ (3 ^ (m + 3)) = 1 := by
        dsimp [α]; rw [← Complex.exp_nat_mul]
        have hnz : ((3 ^ (m + 3) : ℕ) : ℂ) ≠ 0 :=
          by exact_mod_cast (pow_pos (by decide : 0 < 3) _).ne'
        rw [mul_div_cancel₀ _ hnz, Complex.exp_two_pi_mul_I]
      exact IsIntegral.of_pow (pow_pos (by decide : 0 < 3) _) (by rw [hα_pow]; exact isIntegral_one)
  have hMinf_qbar : Minf ≤ qbar := by
    refine iSup_le fun k => ?_
    induction k with
    | zero => exact hFinf_qbar
    | succ m ih =>
      refine hstep_qbar ih ?_
      have hm : β m ∈ qbar := ih (by
        cases m with
        | zero => exact hβ0 ▸ h2_Finf
        | succ j => exact IntermediateField.mem_adjoin_simple_self (G j) (β (j + 1)))
      have hβ3 : IsIntegral ℚ (β (m + 1) ^ 3) := by rw [hβ_step m]; exact hm
      exact IsIntegral.of_pow (by decide) hβ3
  have hK0_Minf : Gieseking.K0 ≤ Minf := hG_le_Minf 0 |>.trans' (hF_le_Finf 0)
  have haFix_Minf : aFix ∈ Minf := hK0_Minf haFix_mem
  have haMove_Minf : aMove ∈ Minf := hK0_Minf haMove_mem
  have hζ_Minf : Gieseking.zeta3 ∈ Minf := hK0_Minf Gieseking.zeta3_mem_K0
  let aFix_q : qbar := ⟨aFix, hMinf_qbar haFix_Minf⟩
  obtain ⟨wFix_q, hwFix_q⟩ := IsAlgClosed.exists_root (X ^ 3 - C aFix_q : qbar[X]) (by
    have : (X ^ 3 - C aFix_q : qbar[X]).degree = 3 := by compute_degree!
    rw [this]; decide)
  let wFix : ℂ := wFix_q.1
  have hwFix_pow : wFix ^ 3 = aFix :=
    congrArg Subtype.val (by simpa [IsRoot.def, sub_eq_zero] using hwFix_q)
  have hwFix_qbar : wFix ∈ qbar := wFix_q.2
  let Ninf : IntermediateField ℚ ℂ := (Minf⟮wFix⟯).restrictScalars ℚ
  have hMinf_Ninf : Minf ≤ Ninf := fun x hx => mem_adjoin_simple_of_mem hx
  have hwFix_Ninf : wFix ∈ Ninf := IntermediateField.mem_adjoin_simple_self Minf wFix
  have hNinf_qbar : Ninf ≤ qbar := hstep_qbar hMinf_qbar hwFix_qbar
  have hno_aMove_Ninf : ∀ w ∈ Ninf, w ^ 3 ≠ aMove := by
    intro w hw hw3
    have hdesc_aFix : ∃ j : Fin 3, ∃ y ∈ Minf, aMove = y ^ 3 * aFix ^ (j : ℕ) := by
      by_cases hfix_cube : ∃ c ∈ Minf, c ^ 3 = aFix
      · obtain ⟨c0, hc0_Minf, hc0_pow⟩ := hfix_cube
        obtain ⟨r, hr⟩ := Gieseking.eq_zeta3_pow_of_pow_three_eq (hwFix_pow.trans hc0_pow.symm)
        have hwFix_Minf : wFix ∈ Minf := by
          rw [hr]
          exact Minf.mul_mem (Minf.pow_mem hζ_Minf (r : ℕ)) hc0_Minf
        let SM : Subalgebra Minf ℂ := {
          carrier := (Minf : Set ℂ)
          mul_mem' := Minf.mul_mem
          add_mem' := Minf.add_mem
          zero_mem' := Minf.zero_mem
          algebraMap_mem' := fun ⟨c, hc⟩ => hc
        }
        let Minf_over : IntermediateField Minf ℂ := {
          SM with
          inv_mem' := fun _ hz => Minf.inv_mem hz
        }
        have hle : Minf⟮wFix⟯ ≤ Minf_over :=
          IntermediateField.adjoin_le_iff.mpr (by
            intro z hz; simp only [Set.mem_singleton_iff] at hz; subst hz; exact hwFix_Minf)
        exact ⟨0, w, hle hw, by simpa using hw3.symm⟩
      · have hno_aFix : ∀ c ∈ Minf, c ^ 3 ≠ aFix := fun c hc h => hfix_cube ⟨c, hc, h⟩
        exact Gieseking.cube_descent_step Minf hζ_Minf haFix_Minf hno_aFix hwFix_pow
          haMove_Minf hw hw3
    obtain ⟨j, y, hy_Minf, hy_eq⟩ := hdesc_aFix
    let y1 : ℂ := y * aFix
    have hy1_Minf : y1 ∈ Minf := Minf.mul_mem hy_Minf haFix_Minf
    have hj3 : (j : ℕ) + (3 - (j : ℕ)) = 3 := by omega
    have hy1_pow : y1 ^ 3 = aMove * aFix ^ (3 - (j : ℕ)) := by
      calc y1 ^ 3 = y ^ 3 * aFix ^ ((j : ℕ) + (3 - (j : ℕ))) := by
            dsimp [y1]; rw [hj3]; ring
        _ = (y ^ 3 * aFix ^ (j : ℕ)) * aFix ^ (3 - (j : ℕ)) := by rw [pow_add]; ring
        _ = aMove * aFix ^ (3 - (j : ℕ)) := by rw [← hy_eq]
    obtain ⟨k, hy1_Gk⟩ := hmem_Minf y1 hy1_Minf
    have hb_G0 : aMove * aFix ^ (3 - (j : ℕ)) ∈ G 0 :=
      hF_le_Finf 0 (Gieseking.K0.mul_mem haMove_mem (Gieseking.K0.pow_mem haFix_mem (3 - (j : ℕ) : ℕ)))
    have hb_G0_ne : aMove * aFix ^ (3 - (j : ℕ)) ≠ 0 :=
      mul_ne_zero haMove_ne (pow_ne_zero (3 - (j : ℕ)) haFix_ne)
    obtain ⟨s, c, hc_Finf, hcs⟩ := hdesc2 k hb_G0 hb_G0_ne y1 hy1_Gk hy1_pow
    rw [hG0] at hc_Finf
    rw [hβ0] at hcs
    let c1 : ℂ := c * 2
    have hc1_Finf : c1 ∈ Finf := Finf.mul_mem hc_Finf (hF_le_Finf 0 (IntermediateField.natCast_mem Gieseking.K0 2))
    have hs3 : (s : ℕ) + (3 - (s : ℕ)) = 3 := by omega
    have hc1_pow : c1 ^ 3 = aMove * aFix ^ (3 - (j : ℕ)) * 2 ^ (3 - (s : ℕ)) := by
      calc c1 ^ 3 = c ^ 3 * 2 ^ ((s : ℕ) + (3 - (s : ℕ))) := by
            dsimp [c1]; rw [hs3]; ring
        _ = (c ^ 3 * 2 ^ (s : ℕ)) * 2 ^ (3 - (s : ℕ)) := by rw [pow_add]; ring
        _ = aMove * aFix ^ (3 - (j : ℕ)) * 2 ^ (3 - (s : ℕ)) := by rw [← hcs]
    obtain ⟨m, hc1_Fm⟩ := hmem_Finf c1 hc1_Finf
    have hb_F0 : aMove * aFix ^ (3 - (j : ℕ)) * 2 ^ (3 - (s : ℕ)) ∈ F 0 := by
      rw [hF0]
      exact Gieseking.K0.mul_mem
        (Gieseking.K0.mul_mem haMove_mem (Gieseking.K0.pow_mem haFix_mem (3 - (j : ℕ) : ℕ)))
        (Gieseking.K0.pow_mem (IntermediateField.natCast_mem Gieseking.K0 2) (3 - (s : ℕ) : ℕ))
    have hb_F0_ne : aMove * aFix ^ (3 - (j : ℕ)) * 2 ^ (3 - (s : ℕ)) ≠ 0 :=
      mul_ne_zero hb_G0_ne (pow_ne_zero (3 - (s : ℕ)) h2_ne)
    obtain ⟨r, d, hd0, hbd⟩ := hdesc1 m hb_F0 hb_F0_ne c1 hc1_Fm hc1_pow
    rw [hF0] at hd0
    rw [hα0] at hbd
    have hzr : Gieseking.zeta9 ^ (r : ℕ) * Gieseking.zeta9 ^ ((9 - (r : ℕ)) % 9) = 1 := by
      fin_cases r <;> simp
      · rw [show Gieseking.zeta9 * Gieseking.zeta9 ^ 8 = Gieseking.zeta9 ^ 9 by ring,
          Gieseking.zeta9_pow_nine]
      · rw [show Gieseking.zeta9 ^ 2 * Gieseking.zeta9 ^ 7 = Gieseking.zeta9 ^ 9 by ring,
          Gieseking.zeta9_pow_nine]
    have hcontra : d ^ 3 = aMove * aFix ^ (3 - (j : ℕ)) * 2 ^ (3 - (s : ℕ)) *
        Gieseking.zeta9 ^ ((9 - (r : ℕ)) % 9) := by
      calc d ^ 3 = (d ^ 3 * Gieseking.zeta9 ^ (r : ℕ)) *
              Gieseking.zeta9 ^ ((9 - (r : ℕ)) % 9) := by
            rw [mul_assoc, hzr, mul_one]
        _ = aMove * aFix ^ (3 - (j : ℕ)) * 2 ^ (3 - (s : ℕ)) *
              Gieseking.zeta9 ^ ((9 - (r : ℕ)) % 9) := by rw [← hbd]
    exact hno (3 - (j : ℕ)) (3 - (s : ℕ)) ((9 - (r : ℕ)) % 9) ⟨d, hd0, hcontra⟩
  have hζ_pow_mem : ∀ n : ℕ, ∀ ζ : ℂ, ζ ^ (3 ^ n) = 1 → ζ ∈ Finf := by
    intro n ζ hζn
    by_cases hn0 : n = 0
    · subst hn0; simp only [pow_zero, pow_one] at hζn; rw [hζn]; exact Finf.one_mem
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hζn' : ζ ^ (3 ^ (k + 2)) = 1 := by
        rw [pow_succ, pow_mul, hζn, one_pow]
      have hαk_mem : α k ∈ F k := by
        cases k with
        | zero => exact hα0 ▸ Gieseking.zeta9_mem_K0
        | succ m => exact IntermediateField.mem_adjoin_simple_self (F m) (α (m + 1))
      have hαk_pow : α k ^ (3 ^ (k + 2)) = 1 := by
        dsimp [α]; rw [← Complex.exp_nat_mul]
        have hnz : ((3 ^ (k + 2) : ℕ) : ℂ) ≠ 0 :=
          by exact_mod_cast (pow_pos (by decide : 0 < 3) _).ne'
        rw [mul_div_cancel₀ _ hnz, Complex.exp_two_pi_mul_I]
      have hinj : Set.InjOn (fun m : ℕ => α k ^ m) (Finset.range (3 ^ (k + 2))) := by
        have hle_case : ∀ a b : ℕ, a < 3 ^ (k + 2) → b < 3 ^ (k + 2) → a ≤ b →
            α k ^ a = α k ^ b → a = b := by
          intro a b ha hb hle heq
          dsimp [α] at heq
          rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int] at heq
          obtain ⟨j, hj⟩ := heq
          have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
          have hN : ((3 ^ (k + 2) : ℕ) : ℂ) ≠ 0 := by
            exact_mod_cast (pow_pos (by decide : 0 < 3) (k + 2)).ne'
          have hratio : ((a : ℂ) - b) / ((3 ^ (k + 2) : ℕ) : ℂ) = j := by
            apply mul_right_cancel₀ h2piI
            linear_combination hj
          have hintC : ((a : ℤ) - b : ℂ) = ((j * (3 ^ (k + 2) : ℕ) : ℤ) : ℂ) := by
            calc ((a : ℤ) - b : ℂ) = (a : ℂ) - b := by push_cast; ring
              _ = (((a : ℂ) - b) / ((3 ^ (k + 2) : ℕ) : ℂ)) * ((3 ^ (k + 2) : ℕ) : ℂ) := by
                  rw [div_mul_cancel₀ _ hN]
              _ = ((j * (3 ^ (k + 2) : ℕ) : ℤ) : ℂ) := by rw [hratio]; push_cast; ring
          have hintZ : (a : ℤ) - b = j * (3 ^ (k + 2) : ℕ) := by exact_mod_cast hintC
          let N : ℤ := (3 ^ (k + 2) : ℕ)
          have h1 : (b : ℤ) - a = (3 ^ (k + 2) : ℕ) * (-j) := by linear_combination -hintZ
          have hdvd : N ∣ (b : ℤ) - a := ⟨-j, h1⟩
          have hlt : (b : ℤ) - a < N := by change (b : ℤ) - a < (3 ^ (k + 2) : ℕ); omega
          have hge : 0 ≤ (b : ℤ) - a := by omega
          have hzero : (b : ℤ) - a = 0 := by
            by_contra hnz
            have hpos : 0 < (b : ℤ) - a := lt_of_le_of_ne hge (Ne.symm hnz)
            exact absurd (Int.le_of_dvd hpos hdvd) (not_le_of_gt hlt)
          omega
        intro m₁ hm₁ m₂ hm₂ heq
        rw [Finset.coe_range, Set.mem_Iio] at hm₁ hm₂
        rcases le_or_gt m₁ m₂ with hle | hlt
        · exact hle_case m₁ m₂ hm₁ hm₂ hle heq
        · exact (hle_case m₂ m₁ hm₂ hm₁ hlt.le heq.symm).symm
      let S : Finset ℂ := (Finset.range (3 ^ (k + 2))).image (fun m => α k ^ m)
      have hScard : S.card = 3 ^ (k + 2) := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      let P : ℂ[X] := X ^ (3 ^ (k + 2)) - 1
      have hPne : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (pow_pos (by decide) _) 1
      have hSub : S ⊆ P.roots.toFinset := by
        intro z hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, IsRoot.def]
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz
        simp only [P, eval_sub, eval_pow, eval_X, eval_one]
        rw [← pow_mul, mul_comm m _, pow_mul, hαk_pow, one_pow, sub_self]
      have hcard_le : P.roots.toFinset.card ≤ 3 ^ (k + 2) := by
        calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
          _ ≤ P.natDegree := Polynomial.card_roots' P
          _ ≤ 3 ^ (k + 2) := by dsimp [P]; compute_degree!
      have hEq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hSub (by omega)
      have hζ_mem : ζ ∈ S := by
        rw [hEq, Multiset.mem_toFinset, Polynomial.mem_roots hPne, IsRoot.def]
        simp [P, hζn']
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hζ_mem
      exact hF_le_Finf k ((F k).pow_mem hαk_mem m)
  have hr_pow_mem : ∀ n : ℕ, ∀ r : ℂ, r ^ (3 ^ n) = 2 → r ∈ Minf := by
    intro n r hrn
    have hβn_pow : β n ^ (3 ^ n) = 2 := by
      clear hrn
      induction n with
      | zero => simp [hβ0]
      | succ k ih => rw [pow_succ', pow_mul, hβ_step k, ih]
    have hβn_ne : β n ≠ 0 := by
      intro h0
      rw [h0, zero_pow (pow_ne_zero n (by decide))] at hβn_pow
      exact h2_ne hβn_pow.symm
    have hq_pow : (r / β n) ^ (3 ^ n) = 1 := by
      rw [div_pow, hrn, hβn_pow, div_self h2_ne]
    have hq_mem : r / β n ∈ Minf := hG_le_Minf 0 (hζ_pow_mem n _ hq_pow)
    have hβ_mem : β n ∈ Minf := by
      have hm : β n ∈ G n := by
        cases n with
        | zero => exact hβ0 ▸ (hG0 ▸ h2_Finf)
        | succ k => exact IntermediateField.mem_adjoin_simple_self (G k) (β (k + 1))
      exact hG_le_Minf n hm
    have heq : r = (r / β n) * β n := (div_mul_cancel₀ r hβn_ne).symm
    rw [heq]
    exact Minf.mul_mem hq_mem hβ_mem
  let Nq : IntermediateField ℚ qbar := Ninf.comap qbar.val
  have hK0_Ninf : Gieseking.K0 ≤ Ninf := hK0_Minf.trans hMinf_Ninf
  have haMove_Ninf : aMove ∈ Ninf := hK0_Ninf haMove_mem
  have hζ_Ninf : Gieseking.zeta3 ∈ Ninf := hK0_Ninf Gieseking.zeta3_mem_K0
  let αq : qbar := ⟨aMove, hNinf_qbar haMove_Ninf⟩
  let ζq : qbar := ⟨Gieseking.zeta3, hNinf_qbar hζ_Ninf⟩
  have hα_Nq : αq ∈ Nq := haMove_Ninf
  have hζ_Nq : ζq ∈ Nq := hζ_Ninf
  obtain ⟨w0, hw0⟩ := IsAlgClosed.exists_root (X ^ 3 - C αq : qbar[X]) (by
    have : (X ^ 3 - C αq : qbar[X]).degree = 3 := by compute_degree!
    rw [this]; decide)
  have hw0_pow : w0 ^ 3 = αq := by
    simpa [IsRoot.def, sub_eq_zero] using hw0
  have hw0_C : (w0 : ℂ) ^ 3 = aMove := congrArg Subtype.val hw0_pow
  have hno_Nq : ∀ c : Nq, c ^ 3 ≠ ⟨αq, hα_Nq⟩ := by
    intro ⟨c, hc⟩ heq
    exact hno_aMove_Ninf c.1 hc (congrArg (fun x : Nq => ((x : qbar) : ℂ)) heq)
  let fpoly : Nq[X] := X ^ 3 - C ⟨αq, hα_Nq⟩
  have hf_irr : Irreducible fpoly := Gieseking.irreducible_X_pow_three_sub hno_Nq
  have hmin : minpoly Nq w0 = fpoly := (minpoly.eq_of_irreducible_of_monic hf_irr
    (by simp [fpoly, hw0_pow]) (monic_X_pow_sub_C _ (by decide))).symm
  have hw0_int : IsIntegral Nq w0 := ⟨fpoly, monic_X_pow_sub_C _ (by decide), by simp [fpoly, hw0_pow]⟩
  let pb := IntermediateField.adjoin.powerBasis hw0_int
  let ζM : Nq⟮w0⟯ := algebraMap Nq Nq⟮w0⟯ ⟨ζq, hζ_Nq⟩
  have hζw0 : aeval (ζM * pb.gen) (minpoly Nq (pb.gen : Nq⟮w0⟯)) = 0 := by
    have hmin_pb : minpoly Nq (pb.gen : Nq⟮w0⟯) = fpoly := by
      refine (minpoly.eq_of_irreducible_of_monic hf_irr (Subtype.ext ?_)
        (monic_X_pow_sub_C _ (by decide))).symm
      simp only [fpoly, map_sub, map_pow, aeval_X, aeval_C, Subalgebra.coe_zero]
      change (pb.gen : qbar) ^ 3 - αq = 0
      rw [show (pb.gen : qbar) = w0 from rfl, hw0_pow, sub_self]
    rw [hmin_pb]
    apply Subtype.ext
    simp only [fpoly, map_sub, map_pow, aeval_X, aeval_C]
    have hζ3q : ζq ^ 3 = 1 := Subtype.ext Gieseking.zeta3_cubed
    change (ζq * w0) ^ 3 - αq = 0
    rw [mul_pow, hζ3q, one_mul, hw0_pow, sub_self]
  let τ0 : Nq⟮w0⟯ →ₐ[Nq] Nq⟮w0⟯ := pb.lift (ζM * pb.gen) hζw0
  have hτ0_cube : τ0.comp (τ0.comp τ0) = AlgHom.id Nq Nq⟮w0⟯ := by
    apply pb.algHom_ext
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq]
    have hgen : τ0 pb.gen = ζM * pb.gen := pb.lift_gen _ _
    rw [hgen, map_mul, hgen, AlgHom.commutes, map_mul, map_mul, hgen, AlgHom.commutes]
    apply Subtype.ext
    have hζ3q : ζq ^ 3 = 1 := Subtype.ext Gieseking.zeta3_cubed
    change ζq * (ζq * (ζq * w0)) = w0
    calc ζq * (ζq * (ζq * w0)) = ζq ^ 3 * w0 := by ring
      _ = w0 := by rw [hζ3q, one_mul]
  let e0 : Nq⟮w0⟯ ≃ₐ[Nq] Nq⟮w0⟯ := {
    τ0 with
    invFun := τ0.comp τ0
    left_inv := fun x => DFunLike.congr_fun hτ0_cube x
    right_inv := fun x => by
      change τ0 (τ0 (τ0 x)) = x
      exact DFunLike.congr_fun hτ0_cube x
  }
  have : Algebra.IsAlgebraic Nq qbar := by
    have : Algebra.IsAlgebraic ℚ qbar := inferInstance
    exact Algebra.IsAlgebraic.tower_top (K := ℚ) (L := Nq) (A := qbar)
  have : Normal Nq qbar := normal_iff.mpr fun x =>
    ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  let τq : qbar ≃ₐ[Nq] qbar := e0.liftNormal qbar
  let τGQ : GQ := τq.restrictScalars ℚ
  obtain ⟨σ, hσ_res⟩ := galRes_surjective τGQ
  have hσ_fix_Ninf : ∀ x ∈ Ninf, σ x = x := by
    intro x hx
    have hxq : x ∈ qbar := hNinf_qbar hx
    have hxNq : (⟨x, hxq⟩ : qbar) ∈ Nq := hx
    have h1 := congrArg (fun g : GQ => (g ⟨x, hxq⟩ : ℂ)) hσ_res
    rw [coe_galRes] at h1
    change σ x = ((τq (algebraMap Nq qbar ⟨⟨x, hxq⟩, hxNq⟩) : qbar) : ℂ) at h1
    rw [τq.commutes] at h1
    exact h1
  have hσ_K0 : ∀ x ∈ Gieseking.K0, σ x = x := fun x hx => hσ_fix_Ninf x (hK0_Ninf hx)
  have hσ_μ : ∀ (n : ℕ) (ζ : ℂ), ζ ^ (3 ^ n) = 1 → σ ζ = ζ :=
    fun n ζ hζn => hσ_fix_Ninf ζ (hMinf_Ninf (hG_le_Minf 0 (hζ_pow_mem n ζ hζn)))
  have hσ_2 : ∀ (n : ℕ) (w : ℂ), w ^ (3 ^ n) = 2 → σ w = w :=
    fun n w hwn => hσ_fix_Ninf w (hMinf_Ninf (hr_pow_mem n w hwn))
  have hσ_1mI : ∀ (n : ℕ) (w : ℂ), w ^ (3 ^ n) = 1 - Complex.I → σ w = w :=
    sigma_fixes_one_sub_I_pow_roots σ hσ_K0 hσ_μ hσ_2
  have hσ_fix : ∀ w : ℂ, w ^ 3 = aFix → σ w = w := by
    intro w hw
    obtain ⟨r, hr⟩ := Gieseking.eq_zeta3_pow_of_pow_three_eq (hw.trans hwFix_pow.symm)
    have hw_Ninf : w ∈ Ninf := by
      rw [hr]
      exact Ninf.mul_mem (Ninf.pow_mem hζ_Ninf (r : ℕ)) hwFix_Ninf
    exact hσ_fix_Ninf w hw_Ninf
  refine ⟨σ, hσ_K0, hσ_μ, hσ_2, hσ_1mI, hσ_fix, ?_⟩
  intro w hw hsw
  obtain ⟨r, hr⟩ := Gieseking.eq_zeta3_pow_of_pow_three_eq (hw.trans hw0_C.symm)
  have hw0_σ : σ (w0 : ℂ) = Gieseking.zeta3 * (w0 : ℂ) := by
    have h1 := congrArg (fun g : GQ => (g w0 : ℂ)) hσ_res
    rw [coe_galRes] at h1
    have h2 : τGQ w0 =
        τq (algebraMap Nq⟮w0⟯ qbar ⟨w0, IntermediateField.mem_adjoin_simple_self Nq w0⟩) := rfl
    rw [h1, h2, e0.liftNormal_commutes]
    have hgen : e0 ⟨w0, IntermediateField.mem_adjoin_simple_self Nq w0⟩ =
        ζM * pb.gen := pb.lift_gen _ hζw0
    simp [hgen, ζM, pb, ζq]
  have hw_ne0 : (w0 : ℂ) ≠ 0 := by
    intro h0; rw [h0] at hw0_C; simp at hw0_C; exact haMove_ne hw0_C.symm
  have hζr_fix : σ (Gieseking.zeta3 ^ (r : ℕ)) = Gieseking.zeta3 ^ (r : ℕ) := by
    rw [map_pow, hσ_fix_Ninf Gieseking.zeta3 hζ_Ninf]
  have hsw_val : σ w = Gieseking.zeta3 * w := by
    rw [hr, map_mul, hζr_fix, hw0_σ]; ring
  rw [hsw_val] at hsw
  have hzeta1 : Gieseking.zeta3 = 1 := by
    have hw_ne : w ≠ 0 := by
      rw [hr]
      exact mul_ne_zero (pow_ne_zero _ (by
        intro h; have h3 := Gieseking.zeta3_cubed; rw [h] at h3; norm_num at h3)) hw_ne0
    apply mul_right_cancel₀ hw_ne
    simpa [one_mul] using hsw
  exact Gieseking.zeta3_ne_one hzeta1

theorem exists_joint_gal_1 :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
      (∀ x ∈ Gieseking.K0, σ x = x) ∧
      (∀ (n : ℕ) (ζ : ℂ), ζ ^ (3 ^ n) = 1 → σ ζ = ζ) ∧
      (∀ (n : ℕ) (w : ℂ), w ^ (3 ^ n) = 2 → σ w = w) ∧
      (∀ (n : ℕ) (w : ℂ), w ^ (3 ^ n) = 1 - Complex.I → σ w = w) ∧
      (∀ w : ℂ, w ^ 3 = Catalan.alphaI → σ w = w) ∧
      (∀ w : ℂ, w ^ 3 = Gieseking.alphaY → σ w ≠ w) :=
  exists_joint_gal_aux (hCat_le_Gies Catalan.alphaI_mem_K0) Catalan.alphaI_ne_zero
    Gieseking.alphaY_mem_K0 Gieseking.alphaY_ne_zero not_cube_alphaGies_mul_K0

theorem exists_joint_gal_2 :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
      (∀ x ∈ Gieseking.K0, σ x = x) ∧
      (∀ (n : ℕ) (ζ : ℂ), ζ ^ (3 ^ n) = 1 → σ ζ = ζ) ∧
      (∀ (n : ℕ) (w : ℂ), w ^ (3 ^ n) = 2 → σ w = w) ∧
      (∀ (n : ℕ) (w : ℂ), w ^ (3 ^ n) = 1 - Complex.I → σ w = w) ∧
      (∀ w : ℂ, w ^ 3 = Gieseking.alphaY → σ w = w) ∧
      (∀ w : ℂ, w ^ 3 = Catalan.alphaI → σ w ≠ w) :=
  exists_joint_gal_aux Gieseking.alphaY_mem_K0 Gieseking.alphaY_ne_zero
    (hCat_le_Gies Catalan.alphaI_mem_K0) Catalan.alphaI_ne_zero not_cube_alphaCat_mul_K0

end OAI.NumberTheory.Transcendence.Joint
