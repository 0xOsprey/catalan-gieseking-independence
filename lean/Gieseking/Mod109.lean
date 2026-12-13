module

public import Mathlib
public import OAI.NumberTheory.Transcendence.Shared.DenseNF

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Gieseking

open Complex IntermediateField Polynomial

/-- Primitive ninth root of unity $\zeta_9 = e^{2\pi i / 9}$. -/
def zeta9 : ℂ := Complex.exp (2 * Real.pi * I / 9)

/-- Primitive cube root of unity $\zeta_3 = \zeta_9^3 = e^{2\pi i / 3}$. -/
def zeta3 : ℂ := zeta9 ^ 3

theorem zeta9_pow_nine : zeta9 ^ 9 = 1 := by
  unfold zeta9
  rw [← Complex.exp_nat_mul]
  have h : ((9 : ℕ) : ℂ) * (2 * Real.pi * I / 9) = 2 * Real.pi * I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

theorem zeta3_eq : zeta3 = (-1 + Real.sqrt 3 * I) / 2 := by
  unfold zeta3 zeta9
  rw [← Complex.exp_nat_mul]
  have h1 : ((3 : ℕ) : ℂ) * (2 * Real.pi * I / 9) = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h1, Complex.exp_mul_I]
  have hc : Complex.cos ((2 * Real.pi / 3 : ℝ) : ℂ) = (-1 / 2 : ℂ) := by
    rw [← Complex.ofReal_cos]
    have h : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
      ring
    rw [h]; push_cast; ring
  have hs : Complex.sin ((2 * Real.pi / 3 : ℝ) : ℂ) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin]
    have h : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [h]
  rw [hc, hs]
  push_cast; ring

theorem zeta3_sq_add : zeta3 ^ 2 + zeta3 + 1 = 0 := by
  rw [zeta3_eq]
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h2 : ((-1 + (Real.sqrt 3 : ℂ) * I) / 2) ^ 2 + ((-1 + (Real.sqrt 3 : ℂ) * I) / 2) + 1 =
      (1 / 4 : ℂ) * ((Real.sqrt 3 : ℂ) ^ 2 * I ^ 2 + 3) := by ring
  rw [h2, I_sq, mul_neg_one, ← h3]
  ring

theorem zeta3_cubed : zeta3 ^ 3 = 1 := by
  linear_combination (zeta3 - 1) * zeta3_sq_add

theorem zeta3_ne_one : zeta3 ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  rw [zeta3_eq] at him
  simp at him

theorem zeta9_minpoly_eval : zeta9 ^ 6 + zeta9 ^ 3 + 1 = 0 := by
  have h : zeta9 ^ 6 + zeta9 ^ 3 + 1 = zeta3 ^ 2 + zeta3 + 1 := by
    unfold zeta3; ring
  rw [h]
  exact zeta3_sq_add

theorem zeta9_ne_one : zeta9 ≠ 1 := by
  intro h
  apply zeta3_ne_one
  unfold zeta3
  rw [h, one_pow]

/-- Base field $K_0 = \mathbb{Q}(i, \zeta_9) = \mathbb{Q}(\zeta_{36}) \subset \mathbb{C}$. -/
def K0 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({I, zeta9} : Set ℂ)

theorem I_mem_K0 : I ∈ K0 :=
  subset_adjoin ℚ ({I, zeta9} : Set ℂ) (by simp)

theorem zeta9_mem_K0 : zeta9 ∈ K0 :=
  subset_adjoin ℚ ({I, zeta9} : Set ℂ) (by simp)

theorem zeta3_mem_K0 : zeta3 ∈ K0 := by
  unfold zeta3
  exact K0.pow_mem zeta9_mem_K0 3

theorem sqrt3_mem_K0 : (Real.sqrt 3 : ℂ) ∈ K0 := by
  have h : (Real.sqrt 3 : ℂ) = (zeta3 + zeta3 + 1) * (-I) := by
    rw [zeta3_eq]
    have h1 : ((-1 + (Real.sqrt 3 : ℂ) * I) / 2 + (-1 + (Real.sqrt 3 : ℂ) * I) / 2 + 1) * (-I) =
        -(Real.sqrt 3 : ℂ) * I ^ 2 := by ring
    rw [h1, I_sq]; ring
  rw [h]
  exact K0.mul_mem (K0.add_mem (K0.add_mem zeta3_mem_K0 zeta3_mem_K0) K0.one_mem)
    (K0.neg_mem I_mem_K0)

theorem isIntegral_I : IsIntegral ℚ I :=
  IsIntegral.of_pow (n := 2) (by decide) (by rw [I_sq]; exact isIntegral_one.neg)

theorem isIntegral_zeta9 : IsIntegral ℚ zeta9 :=
  IsIntegral.of_pow (n := 9) (by decide) (by rw [zeta9_pow_nine]; exact isIntegral_one)

instance : NumberField K0 := by
  have hfin : FiniteDimensional ℚ K0 :=
    IntermediateField.finiteDimensional_adjoin fun x hx => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact isIntegral_I
      · exact isIntegral_zeta9
  exact NumberField.of_module_finite ℚ K0

theorem dense_K0 : Dense (K0 : Set ℂ) :=
  dense_of_I_mem I_mem_K0

/-- Basepoint $\zeta_6 = -\zeta_9^6 = \frac{1 + \sqrt{3} i}{2} = e^{\pi i / 3}$. -/
def ptZeta6Val : ℂ := -zeta9 ^ 6

theorem ptZeta6Val_eq : ptZeta6Val = (1 + Real.sqrt 3 * I) / 2 := by
  unfold ptZeta6Val
  have h1 : -zeta9 ^ 6 = zeta3 + 1 := by
    unfold zeta3
    linear_combination -zeta9_minpoly_eval
  rw [h1, zeta3_eq]
  ring

theorem ptZeta6Val_eq_exp : ptZeta6Val = Complex.exp (Real.pi * I / 3) := by
  rw [ptZeta6Val_eq]
  have h1 : (Real.pi * I / 3 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) * I := by push_cast; ring
  rw [h1, Complex.exp_mul_I]
  have hc : Complex.cos ((Real.pi / 3 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_three]; push_cast; ring
  have hs : Complex.sin ((Real.pi / 3 : ℝ) : ℂ) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_three]
  rw [hc, hs]
  push_cast; ring

theorem ptZeta6Val_mem_K0 : ptZeta6Val ∈ K0 := by
  unfold ptZeta6Val
  exact K0.neg_mem (K0.pow_mem zeta9_mem_K0 6)

theorem ptZeta6Val_eq_cube : ptZeta6Val = (-zeta9 ^ 2) ^ 3 := by
  unfold ptZeta6Val
  ring

theorem one_sub_ptZeta6Val_eq_cube : 1 - ptZeta6Val = (-zeta9) ^ 3 := by
  unfold ptZeta6Val
  linear_combination zeta9_minpoly_eval

theorem ptZeta6Val_pow_three : ptZeta6Val ^ 3 = -1 := by
  rw [ptZeta6Val_eq_cube]
  have h : ((-zeta9 ^ 2) ^ 3) ^ 3 = -(zeta9 ^ 9) ^ 2 := by ring
  rw [h, zeta9_pow_nine, one_pow]

theorem one_sub_ptZeta6Val_pow_three : (1 - ptZeta6Val) ^ 3 = -1 := by
  rw [one_sub_ptZeta6Val_eq_cube]
  have h : ((-zeta9) ^ 3) ^ 3 = -(zeta9 ^ 9) := by ring
  rw [h, zeta9_pow_nine]

/-- Fiber parameter at $y = \zeta_6$ (taking $u = -\zeta_9^2$):
$\alpha(\zeta_6) = \frac{1 - \zeta_3(-\zeta_9^2)}{1 - \zeta_3^2(-\zeta_9^2)} = \frac{1 + \zeta_9^5}{1 + \zeta_9^8}$. -/
def alphaY : ℂ := (1 - zeta3 * (-zeta9 ^ 2)) / (1 - zeta3 ^ 2 * (-zeta9 ^ 2))

theorem one_add_zeta9_pow_eight_ne_zero : 1 + zeta9 ^ 8 ≠ 0 := by
  intro h
  have h8 : zeta9 ^ 8 = -1 := by linear_combination h
  have h72 : (zeta9 ^ 8) ^ 9 = (-1 : ℂ) ^ 9 := by rw [h8]
  have h1 : (zeta9 ^ 8) ^ 9 = (zeta9 ^ 9) ^ 8 := by ring
  rw [h1, zeta9_pow_nine, one_pow] at h72
  norm_num at h72

theorem alphaY_eq : alphaY = (1 + zeta9 ^ 5) / (1 + zeta9 ^ 8) := by
  unfold alphaY zeta3
  ring

theorem alphaY_mem_K0 : alphaY ∈ K0 := by
  unfold alphaY
  exact K0.div_mem
    (K0.sub_mem K0.one_mem (K0.mul_mem zeta3_mem_K0 (K0.neg_mem (K0.pow_mem zeta9_mem_K0 2))))
    (K0.sub_mem K0.one_mem
      (K0.mul_mem (K0.pow_mem zeta3_mem_K0 2) (K0.neg_mem (K0.pow_mem zeta9_mem_K0 2))))

theorem alphaY_ne_zero : alphaY ≠ 0 := by
  rw [alphaY_eq]
  refine div_ne_zero ?_ one_add_zeta9_pow_eight_ne_zero
  intro h
  have h5 : zeta9 ^ 5 = -1 := by linear_combination h
  have h45 : (zeta9 ^ 5) ^ 9 = (-1 : ℂ) ^ 9 := by rw [h5]
  have h1 : (zeta9 ^ 5) ^ 9 = (zeta9 ^ 9) ^ 5 := by ring
  rw [h1, zeta9_pow_nine, one_pow] at h45
  norm_num at h45

theorem alpha_minus1_eq : (1 - zeta3 * (-1)) / (1 - zeta3 ^ 2 * (-1)) = zeta3 := by
  have hd : 1 - zeta3 ^ 2 * (-1) ≠ 0 := by
    intro h
    have h1 : zeta3 = 0 := by linear_combination -h + zeta3_sq_add
    have h2 := zeta3_cubed
    rw [h1] at h2
    norm_num at h2
  rw [div_eq_iff hd]
  linear_combination -zeta3_cubed

/-- Mod-109 arithmetic witness: $\zeta_9$ (hence $\zeta_3$) and $2$ are cubes in
$\mathbb{F}_{109}^\times$, while $\alpha(\zeta_6) \equiv 83$ is not. -/
theorem mod109_noncube :
    (76 : ZMod 109) ^ 2 + 1 = 0 ∧
    (66 : ZMod 109) ^ 6 + (66 : ZMod 109) ^ 3 + 1 = 0 ∧
    (66 : ZMod 109) ^ 3 = 63 ∧
    (66 : ZMod 109) ^ 36 = 1 ∧
    (2 : ZMod 109) ^ 36 = 1 ∧
    (1 + (66 : ZMod 109) ^ 8 : ZMod 109) ≠ 0 ∧
    (1 + (66 : ZMod 109) ^ 5 : ZMod 109) = 83 * (1 + (66 : ZMod 109) ^ 8) ∧
    (83 : ZMod 109) ^ 36 ≠ 1 := by
  decide

/-- Mod-541 arithmetic witness: $\zeta_9$ (hence $\zeta_3$) is a cube in
$\mathbb{F}_{541}^\times$, while $2$ is not. -/
theorem mod541_noncube :
    (52 : ZMod 541) ^ 2 + 1 = 0 ∧
    (15 : ZMod 541) ^ 6 + (15 : ZMod 541) ^ 3 + 1 = 0 ∧
    (15 : ZMod 541) ^ 180 = 1 ∧
    (2 : ZMod 541) ^ 180 ≠ 1 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · have h9 : (15 : ZMod 541) ^ 9 = 1 := by decide
    rw [show (180 : ℕ) = 9 * 20 by decide, pow_mul, h9, one_pow]
  · have h10 : (2 : ZMod 541) ^ 10 = 483 := by decide
    have h6 : (483 : ZMod 541) ^ 6 = 15 := by decide
    rw [show (180 : ℕ) = 10 * 6 * 3 by decide, pow_mul, pow_mul, h10, h6]
    decide

end OAI.NumberTheory.Transcendence.Gieseking
