import SparsePaving.SummandProduct

/-! The two finite telescoping certificates Z_h and Y_h displayed in Section 2.
Their sums give the rank and coefficient-index recurrences. -/
namespace SparsePaving
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-- The summand v_h(m,d,i) of eq:v-def, with its factors regrouped. -/
def uniformSummand (m d i h : ℕ) : ℚ :=
  (Nat.choose (d+m) i : ℚ)/((d : ℚ)-i) *
    ((Nat.choose (h+i-1) h : ℚ)*Nat.choose (d+h-i) (h+i+1))

theorem uniformCoeff_eq_sum_summands (m d i : ℕ) (hi : 1 ≤ i) :
    uniformCoeff m d i = ∑ h ∈ Finset.range m, uniformSummand m d i h := by
  simp only [uniformCoeff, show i ≠ 0 by omega, ↓reduceIte, uniformSummand,
    Finset.mul_sum]

theorem uniformSummand_succ_h (m d i h : ℕ) (hi : 1 ≤ i) (hd : 2*i+1 ≤ d) :
    uniformSummand m d i (h+1) = uniformSummand m d i h *
      (((h : ℚ)+i)*(d+h-i+1)/((h+1)*(h+i+2))) := by
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+1 ≤ d := by exact_mod_cast hd
  have hh0 : (0 : ℚ) ≤ h := by positivity
  have hA : h+1+i-1 = (h+i-1)+1 := by omega
  have hB : d+(h+1)-i = (d+h-i)+1 := by omega
  have hC : h+1+i+1 = (h+i+1)+1 := by omega
  unfold uniformSummand
  rw [hA,hB,hC,choose_succ_both (h+i-1) h,
    choose_succ_both (d+h-i) (h+i+1)]
  push_cast [Nat.cast_sub (by omega : 1 ≤ h+i), Nat.cast_sub (by omega : i ≤ d+h)]
  field_simp (disch := linarith only [hiq,hdq,hh0])
  ring

theorem uniformSummand_succ_d (m d i h : ℕ) (hi : 1 ≤ i) (hd : 2*i+1 ≤ d) :
    uniformSummand m (d+1) i h = uniformSummand m d i h *
      (((d : ℚ)+m+1)/(d+m-i+1) * (d-i)/(d-i+1) * (d+h-i+1)/(d-2*i)) := by
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+1 ≤ d := by exact_mod_cast hd
  have hh0 : (0 : ℚ) ≤ h := by positivity
  have hm0 : (0 : ℚ) ≤ m := by positivity
  have hA : d+1+m = (d+m)+1 := by omega
  have hB : d+1+h-i = (d+h-i)+1 := by omega
  unfold uniformSummand
  rw [hA,hB,choose_succ_top (d+m) i (by omega),
    choose_succ_top (d+h-i) (h+i+1) (by omega)]
  push_cast [Nat.cast_sub (by omega : i ≤ d+h)]
  field_simp (disch := linarith only [hiq,hdq,hh0,hm0])
  ring

theorem uniformSummand_succ_i (m d i h : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    uniformSummand m d (i+1) h = uniformSummand m d i h *
      (((h : ℚ)+i)/i * (d+m-i)/(i+1) * (d-i)/(d-i-1) *
        (d-2*i-1)*(d-2*i-2)/((d+h-i)*(h+i+2))) := by
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+3 ≤ d := by exact_mod_cast hd
  have hh0 : (0 : ℚ) ≤ h := by positivity
  have hm0 : (0 : ℚ) ≤ m := by positivity
  have hA : h+(i+1)-1 = (h+i-1)+1 := by omega
  have hB : d+h-(i+1) = (d+h-i)-1 := by omega
  have hC : h+(i+1)+1 = (h+i+1)+1 := by omega
  unfold uniformSummand
  rw [hA,hB,hC,choose_succ_bottom (d+m) i (by omega),
    choose_succ_top (h+i-1) h (by omega),
    choose_pred_succ (d+h-i) (h+i+1) (by omega)]
  push_cast [Nat.cast_sub (by omega : 1 ≤ h+i), Nat.cast_sub (by omega : i ≤ d+h)]
  field_simp (disch := linarith only [hiq,hdq,hh0,hm0])
  ring

/-- The polynomial ell(h;d,i) in the two summand certificates. -/
def telescopingEll (h d i : ℚ) : ℚ := d^2-3*d*i-d+3*i^2+i*h+2*i

def telescopingZ (m d i h : ℕ) : ℚ :=
  ((d : ℚ)+m+1)/(d+m-i+1) * (h*(h+i+1)/((d-2*i)*(d-i+1))) *
    uniformSummand m d i h

def telescopingY (m d i h : ℕ) : ℚ :=
  (h*((d : ℚ)+m-i)*telescopingEll h d i /
    (i*(i+1)*(d-i-1)*(d+h-i))) * uniformSummand m d i h

theorem uniformSummand_rank_telescopes (m d i h : ℕ)
    (hi : 1 ≤ i) (hd : 2*i+1 ≤ d) :
    uniformSummand m (d+1) i h - ((d : ℚ)+m+1)/(d+m-i+1)*uniformSummand m d i h =
      telescopingZ m d i (h+1)-telescopingZ m d i h := by
  rw [uniformSummand_succ_d m d i h hi hd]
  unfold telescopingZ
  rw [uniformSummand_succ_h m d i h hi hd]
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+1 ≤ d := by exact_mod_cast hd
  have hh0 : (0 : ℚ) ≤ h := by positivity
  have hm0 : (0 : ℚ) ≤ m := by positivity
  push_cast
  field_simp (disch := linarith only [hiq,hdq,hh0,hm0])
  ring

theorem uniformSummand_index_telescopes (m d i h : ℕ)
    (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    uniformSummand m d (i+1) h - ((i : ℚ)-d-m)/(i+1)*uniformSummand m d i h =
      telescopingY m d i (h+1)-telescopingY m d i h := by
  rw [uniformSummand_succ_i m d i h hi hd]
  unfold telescopingY telescopingEll
  rw [uniformSummand_succ_h m d i h hi (by omega)]
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+3 ≤ d := by exact_mod_cast hd
  have hh0 : (0 : ℚ) ≤ h := by positivity
  have hm0 : (0 : ℚ) ≤ m := by positivity
  push_cast
  field_simp (disch := linarith only [hiq,hdq,hh0,hm0])
  ring

/-- Summing the Z_h identity leaves precisely its upper endpoint. -/
theorem uniformCoeff_rank_telescoping_sum (m d i : ℕ)
    (hi : 1 ≤ i) (hd : 2*i+1 ≤ d) :
    uniformCoeff m (d+1) i - ((d : ℚ)+m+1)/(d+m-i+1)*uniformCoeff m d i =
      telescopingZ m d i m := by
  calc
    _ = ∑ h ∈ Finset.range m,
        (uniformSummand m (d+1) i h - ((d : ℚ)+m+1)/(d+m-i+1)*uniformSummand m d i h) := by
      rw [uniformCoeff_eq_sum_summands m (d+1) i hi,
        uniformCoeff_eq_sum_summands m d i hi, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = ∑ h ∈ Finset.range m, (telescopingZ m d i (h+1)-telescopingZ m d i h) := by
      apply Finset.sum_congr rfl
      intro h _
      exact uniformSummand_rank_telescopes m d i h hi hd
    _ = telescopingZ m d i m-telescopingZ m d i 0 := by
      exact Finset.sum_range_sub (telescopingZ m d i) m
    _ = telescopingZ m d i m := by simp [telescopingZ]

/-- Summing the Y_h identity leaves precisely its upper endpoint. -/
theorem uniformCoeff_index_telescoping_sum (m d i : ℕ)
    (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    uniformCoeff m d (i+1) - ((i : ℚ)-d-m)/(i+1)*uniformCoeff m d i =
      telescopingY m d i m := by
  calc
    _ = ∑ h ∈ Finset.range m,
        (uniformSummand m d (i+1) h - ((i : ℚ)-d-m)/(i+1)*uniformSummand m d i h) := by
      rw [uniformCoeff_eq_sum_summands m d (i+1) (by omega),
        uniformCoeff_eq_sum_summands m d i hi, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = ∑ h ∈ Finset.range m, (telescopingY m d i (h+1)-telescopingY m d i h) := by
      apply Finset.sum_congr rfl
      intro h _
      exact uniformSummand_index_telescopes m d i h hi hd
    _ = telescopingY m d i m-telescopingY m d i 0 := by
      exact Finset.sum_range_sub (telescopingY m d i) m
    _ = telescopingY m d i m := by simp [telescopingY]

def indexBoundaryFactor (m d i : ℚ) : ℚ :=
  m*(d^2-3*d*i-d+3*i^2+i*m+2*i)/(i*(i+1)*(d-i-1)*(d-i))

def rankBoundaryFactor (m d i : ℚ) : ℚ :=
  m*(d+m+1)*(i+m+1)/((d-i)*(d-i+1)*(d-2*i)*(d-i+m+1))

theorem uniformSummand_endpoint (m d i : ℕ) (hd : i ≤ d) :
    uniformSummand m d i m = summandProduct m d i / ((d : ℚ)-i) := by
  unfold uniformSummand summandProduct
  rw [show m+i-1=i+m-1 by omega, show d+m-i=d-i+m by omega,
    show m+i+1=i+m+1 by omega]
  ring

theorem telescopingZ_endpoint (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+1 ≤ d) :
    telescopingZ m d i m = rankBoundaryFactor m d i * summandProduct m d i := by
  unfold telescopingZ rankBoundaryFactor
  rw [uniformSummand_endpoint m d i (by omega)]
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+1 ≤ d := by exact_mod_cast hd
  have hm0 : (0 : ℚ) ≤ m := by positivity
  field_simp (disch := linarith only [hiq,hdq,hm0])
  ring

theorem telescopingY_endpoint (m d i : ℕ) (hi : 1 ≤ i) (hd : 2*i+3 ≤ d) :
    telescopingY m d i m = indexBoundaryFactor m d i * summandProduct m d i := by
  unfold telescopingY telescopingEll indexBoundaryFactor
  rw [uniformSummand_endpoint m d i (by omega)]
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hdq : 2*(i : ℚ)+3 ≤ d := by exact_mod_cast hd
  have hm0 : (0 : ℚ) ≤ m := by positivity
  field_simp (disch := linarith only [hiq,hdq,hm0])

end SparsePaving
