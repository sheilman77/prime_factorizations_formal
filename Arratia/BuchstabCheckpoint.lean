module

public import Arratia.BuchstabMembership
public import Arratia.BuchstabCountLemma
public import Arratia.BuchstabEndpoint
public import Arratia.BuchstabBlocks0
public import Arratia.BuchstabBlocks1
public import Arratia.BuchstabBlocks2
public import Arratia.BuchstabBlocks3
public import Arratia.BuchstabBlocks4
public import Arratia.BuchstabBlocks5
public import Arratia.BuchstabBlocks6
public import Arratia.BuchstabBlocks7
public import Arratia.BuchstabBlocks8
public import Arratia.BuchstabBlocks9

@[expose] public section

/-!
# Exact verification of π(100,000,000)

The sieve removes multiples of all primes up to 10,000, including
the small primes themselves. Thus the survivors are one and the
primes strictly above 10,000.
-/

namespace Arratia.Buchstab
open Arithmetic Bits Scan

structure Span (s t d : ℕ) : Prop where
  count : countBefore 10001 t = countBefore 10001 s + d

theorem span {s d : ℕ} (hs : 0 < s) (h : batches ds 250000 s 4 = d) :
    Span s (s+1000000) d := by
  constructor
  have he := batches_count ds_mem hs (by decide : 250000/16+1 < 65535) 4
  rw [h] at he
  exact he

theorem join {s m t a b : ℕ} (ha : Span s m a) (hb : Span m t b) : Span s t (a+b) :=
  ⟨by rw [hb.count, ha.count, Nat.add_assoc]⟩

theorem tenMillion_0 : Span 1 10000001 663351 :=
  (join (join (join (span (s:=1) (by decide) block_00) (span (s:=1000001) (by decide) block_01))
      (join (span (s:=2000001) (by decide) block_02)
        (join (span (s:=3000001) (by decide) block_03) (span (s:=4000001) (by decide) block_04))))
    (join (join (span (s:=5000001) (by decide) block_05) (span (s:=6000001) (by decide) block_06))
      (join (span (s:=7000001) (by decide) block_07)
        (join (span (s:=8000001) (by decide) block_08) (span (s:=9000001) (by decide) block_09)))))

theorem tenMillion_1 : Span 10000001 20000001 606028 :=
  (join (join (join (span (s:=10000001) (by decide) block_10) (span (s:=11000001) (by decide) block_11))
      (join (span (s:=12000001) (by decide) block_12)
        (join (span (s:=13000001) (by decide) block_13) (span (s:=14000001) (by decide) block_14))))
    (join (join (span (s:=15000001) (by decide) block_15) (span (s:=16000001) (by decide) block_16))
      (join (span (s:=17000001) (by decide) block_17)
        (join (span (s:=18000001) (by decide) block_18) (span (s:=19000001) (by decide) block_19)))))

theorem tenMillion_2 : Span 20000001 30000001 587252 :=
  (join (join (join (span (s:=20000001) (by decide) block_20) (span (s:=21000001) (by decide) block_21))
      (join (span (s:=22000001) (by decide) block_22)
        (join (span (s:=23000001) (by decide) block_23) (span (s:=24000001) (by decide) block_24))))
    (join (join (span (s:=25000001) (by decide) block_25) (span (s:=26000001) (by decide) block_26))
      (join (span (s:=27000001) (by decide) block_27)
        (join (span (s:=28000001) (by decide) block_28) (span (s:=29000001) (by decide) block_29)))))

theorem tenMillion_3 : Span 30000001 40000001 575795 :=
  (join (join (join (span (s:=30000001) (by decide) block_30) (span (s:=31000001) (by decide) block_31))
      (join (span (s:=32000001) (by decide) block_32)
        (join (span (s:=33000001) (by decide) block_33) (span (s:=34000001) (by decide) block_34))))
    (join (join (span (s:=35000001) (by decide) block_35) (span (s:=36000001) (by decide) block_36))
      (join (span (s:=37000001) (by decide) block_37)
        (join (span (s:=38000001) (by decide) block_38) (span (s:=39000001) (by decide) block_39)))))

theorem tenMillion_4 : Span 40000001 50000001 567480 :=
  (join (join (join (span (s:=40000001) (by decide) block_40) (span (s:=41000001) (by decide) block_41))
      (join (span (s:=42000001) (by decide) block_42)
        (join (span (s:=43000001) (by decide) block_43) (span (s:=44000001) (by decide) block_44))))
    (join (join (span (s:=45000001) (by decide) block_45) (span (s:=46000001) (by decide) block_46))
      (join (span (s:=47000001) (by decide) block_47)
        (join (span (s:=48000001) (by decide) block_48) (span (s:=49000001) (by decide) block_49)))))

theorem tenMillion_5 : Span 50000001 60000001 560981 :=
  (join (join (join (span (s:=50000001) (by decide) block_50) (span (s:=51000001) (by decide) block_51))
      (join (span (s:=52000001) (by decide) block_52)
        (join (span (s:=53000001) (by decide) block_53) (span (s:=54000001) (by decide) block_54))))
    (join (join (span (s:=55000001) (by decide) block_55) (span (s:=56000001) (by decide) block_56))
      (join (span (s:=57000001) (by decide) block_57)
        (join (span (s:=58000001) (by decide) block_58) (span (s:=59000001) (by decide) block_59)))))

theorem tenMillion_6 : Span 60000001 70000001 555949 :=
  (join (join (join (span (s:=60000001) (by decide) block_60) (span (s:=61000001) (by decide) block_61))
      (join (span (s:=62000001) (by decide) block_62)
        (join (span (s:=63000001) (by decide) block_63) (span (s:=64000001) (by decide) block_64))))
    (join (join (span (s:=65000001) (by decide) block_65) (span (s:=66000001) (by decide) block_66))
      (join (span (s:=67000001) (by decide) block_67)
        (join (span (s:=68000001) (by decide) block_68) (span (s:=69000001) (by decide) block_69)))))

theorem tenMillion_7 : Span 70000001 80000001 551318 :=
  (join (join (join (span (s:=70000001) (by decide) block_70) (span (s:=71000001) (by decide) block_71))
      (join (span (s:=72000001) (by decide) block_72)
        (join (span (s:=73000001) (by decide) block_73) (span (s:=74000001) (by decide) block_74))))
    (join (join (span (s:=75000001) (by decide) block_75) (span (s:=76000001) (by decide) block_76))
      (join (span (s:=77000001) (by decide) block_77)
        (join (span (s:=78000001) (by decide) block_78) (span (s:=79000001) (by decide) block_79)))))

theorem tenMillion_8 : Span 80000001 90000001 547572 :=
  (join (join (join (span (s:=80000001) (by decide) block_80) (span (s:=81000001) (by decide) block_81))
      (join (span (s:=82000001) (by decide) block_82)
        (join (span (s:=83000001) (by decide) block_83) (span (s:=84000001) (by decide) block_84))))
    (join (join (span (s:=85000001) (by decide) block_85) (span (s:=86000001) (by decide) block_86))
      (join (span (s:=87000001) (by decide) block_87)
        (join (span (s:=88000001) (by decide) block_88) (span (s:=89000001) (by decide) block_89)))))

theorem tenMillion_9 : Span 90000001 100000001 544501 :=
  (join (join (join (span (s:=90000001) (by decide) block_90) (span (s:=91000001) (by decide) block_91))
      (join (span (s:=92000001) (by decide) block_92)
        (join (span (s:=93000001) (by decide) block_93) (span (s:=94000001) (by decide) block_94))))
    (join (join (span (s:=95000001) (by decide) block_95) (span (s:=96000001) (by decide) block_96))
      (join (span (s:=97000001) (by decide) block_97)
        (join (span (s:=98000001) (by decide) block_98) (span (s:=99000001) (by decide) block_99)))))

theorem checkedBlocks : Span 1 100000001 5760227 :=
  (join (join (join tenMillion_0 tenMillion_1)
      (join tenMillion_2
        (join tenMillion_3 tenMillion_4)))
    (join (join tenMillion_5 tenMillion_6)
      (join tenMillion_7
        (join tenMillion_8 tenMillion_9))))


theorem rough_checkpoint : roughCount 10001 100000000 = 5760227 := by
  have h := checkedBlocks.count
  have hz : countBefore 10001 1 = 0 := by simp [countBefore,Finset.range_one]
  rw [hz,zero_add] at h
  have he := Scan.count_eq 10001 100000000
  rw [← h,he]
  norm_num

theorem primeCount_checkpoint : primeCount 100000000 = 5761455 := by
  have h := rough_below_square (by decide : 1 ≤ 10001)
    (by norm_num : ((10001:ℕ):ℝ) ≤ 100000000) (by norm_num)
  rw [rough_checkpoint,rank,ds_primes] at h
  have he : (primeCount 100000000:ℝ) = 5761455 := by norm_num at h; linarith
  exact_mod_cast he

theorem piEndpoint : PiEndpoint := by
  unfold PiEndpoint
  rw [primeCount_checkpoint]
  decide

theorem loose_of_theta (H : SharpTheta) : LoosePi := loose_of_endpoint H piEndpoint

end Arratia.Buchstab
