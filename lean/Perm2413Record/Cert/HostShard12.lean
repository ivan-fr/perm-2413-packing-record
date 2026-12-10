import Perm2413Record.Cert.Tables

namespace Perm2413Record.Cert

/-- Pure-kernel verification of canonical C_4-orbit hosts 583..635 (53 hosts). -/
private theorem h_583 : hostCertOK (hostAt 583) = true := by decide +kernel
private theorem h_584 : hostCertOK (hostAt 584) = true := by decide +kernel
private theorem h_585 : hostCertOK (hostAt 585) = true := by decide +kernel
private theorem h_586 : hostCertOK (hostAt 586) = true := by decide +kernel
private theorem h_587 : hostCertOK (hostAt 587) = true := by decide +kernel
private theorem h_588 : hostCertOK (hostAt 588) = true := by decide +kernel
private theorem h_589 : hostCertOK (hostAt 589) = true := by decide +kernel
private theorem h_590 : hostCertOK (hostAt 590) = true := by decide +kernel
private theorem h_591 : hostCertOK (hostAt 591) = true := by decide +kernel
private theorem h_592 : hostCertOK (hostAt 592) = true := by decide +kernel
private theorem h_593 : hostCertOK (hostAt 593) = true := by decide +kernel
private theorem h_594 : hostCertOK (hostAt 594) = true := by decide +kernel
private theorem h_595 : hostCertOK (hostAt 595) = true := by decide +kernel
private theorem h_596 : hostCertOK (hostAt 596) = true := by decide +kernel
private theorem h_597 : hostCertOK (hostAt 597) = true := by decide +kernel
private theorem h_598 : hostCertOK (hostAt 598) = true := by decide +kernel
private theorem h_599 : hostCertOK (hostAt 599) = true := by decide +kernel
private theorem h_600 : hostCertOK (hostAt 600) = true := by decide +kernel
private theorem h_601 : hostCertOK (hostAt 601) = true := by decide +kernel
private theorem h_602 : hostCertOK (hostAt 602) = true := by decide +kernel
private theorem h_603 : hostCertOK (hostAt 603) = true := by decide +kernel
private theorem h_604 : hostCertOK (hostAt 604) = true := by decide +kernel
private theorem h_605 : hostCertOK (hostAt 605) = true := by decide +kernel
private theorem h_606 : hostCertOK (hostAt 606) = true := by decide +kernel
private theorem h_607 : hostCertOK (hostAt 607) = true := by decide +kernel
private theorem h_608 : hostCertOK (hostAt 608) = true := by decide +kernel
private theorem h_609 : hostCertOK (hostAt 609) = true := by decide +kernel
private theorem h_610 : hostCertOK (hostAt 610) = true := by decide +kernel
private theorem h_611 : hostCertOK (hostAt 611) = true := by decide +kernel
private theorem h_612 : hostCertOK (hostAt 612) = true := by decide +kernel
private theorem h_613 : hostCertOK (hostAt 613) = true := by decide +kernel
private theorem h_614 : hostCertOK (hostAt 614) = true := by decide +kernel
private theorem h_615 : hostCertOK (hostAt 615) = true := by decide +kernel
private theorem h_616 : hostCertOK (hostAt 616) = true := by decide +kernel
private theorem h_617 : hostCertOK (hostAt 617) = true := by decide +kernel
private theorem h_618 : hostCertOK (hostAt 618) = true := by decide +kernel
private theorem h_619 : hostCertOK (hostAt 619) = true := by decide +kernel
private theorem h_620 : hostCertOK (hostAt 620) = true := by decide +kernel
private theorem h_621 : hostCertOK (hostAt 621) = true := by decide +kernel
private theorem h_622 : hostCertOK (hostAt 622) = true := by decide +kernel
private theorem h_623 : hostCertOK (hostAt 623) = true := by decide +kernel
private theorem h_624 : hostCertOK (hostAt 624) = true := by decide +kernel
private theorem h_625 : hostCertOK (hostAt 625) = true := by decide +kernel
private theorem h_626 : hostCertOK (hostAt 626) = true := by decide +kernel
private theorem h_627 : hostCertOK (hostAt 627) = true := by decide +kernel
private theorem h_628 : hostCertOK (hostAt 628) = true := by decide +kernel
private theorem h_629 : hostCertOK (hostAt 629) = true := by decide +kernel
private theorem h_630 : hostCertOK (hostAt 630) = true := by decide +kernel
private theorem h_631 : hostCertOK (hostAt 631) = true := by decide +kernel
private theorem h_632 : hostCertOK (hostAt 632) = true := by decide +kernel
private theorem h_633 : hostCertOK (hostAt 633) = true := by decide +kernel
private theorem h_634 : hostCertOK (hostAt 634) = true := by decide +kernel
private theorem h_635 : hostCertOK (hostAt 635) = true := by decide +kernel

theorem shard12_ok (i : Nat) (hlo : 583 ≤ i) (hhi : i < 636) :
    hostCertOK (hostAt i) = true := by
  have hd : i - 583 < 53 := by omega
  have heq : i = 583 + (i - 583) := by omega
  rw [heq]
  match i - 583, hd with
  | 0, _ => exact h_583
  | 1, _ => exact h_584
  | 2, _ => exact h_585
  | 3, _ => exact h_586
  | 4, _ => exact h_587
  | 5, _ => exact h_588
  | 6, _ => exact h_589
  | 7, _ => exact h_590
  | 8, _ => exact h_591
  | 9, _ => exact h_592
  | 10, _ => exact h_593
  | 11, _ => exact h_594
  | 12, _ => exact h_595
  | 13, _ => exact h_596
  | 14, _ => exact h_597
  | 15, _ => exact h_598
  | 16, _ => exact h_599
  | 17, _ => exact h_600
  | 18, _ => exact h_601
  | 19, _ => exact h_602
  | 20, _ => exact h_603
  | 21, _ => exact h_604
  | 22, _ => exact h_605
  | 23, _ => exact h_606
  | 24, _ => exact h_607
  | 25, _ => exact h_608
  | 26, _ => exact h_609
  | 27, _ => exact h_610
  | 28, _ => exact h_611
  | 29, _ => exact h_612
  | 30, _ => exact h_613
  | 31, _ => exact h_614
  | 32, _ => exact h_615
  | 33, _ => exact h_616
  | 34, _ => exact h_617
  | 35, _ => exact h_618
  | 36, _ => exact h_619
  | 37, _ => exact h_620
  | 38, _ => exact h_621
  | 39, _ => exact h_622
  | 40, _ => exact h_623
  | 41, _ => exact h_624
  | 42, _ => exact h_625
  | 43, _ => exact h_626
  | 44, _ => exact h_627
  | 45, _ => exact h_628
  | 46, _ => exact h_629
  | 47, _ => exact h_630
  | 48, _ => exact h_631
  | 49, _ => exact h_632
  | 50, _ => exact h_633
  | 51, _ => exact h_634
  | 52, _ => exact h_635
  | _ + 53, h => exact absurd h (by omega)

end Perm2413Record.Cert
