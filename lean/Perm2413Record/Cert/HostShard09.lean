import Perm2413Record.Cert.Tables

namespace Perm2413Record.Cert

/-- Pure-kernel verification of canonical C_4-orbit hosts 424..476 (53 hosts). -/
private theorem h_424 : hostCertOK (hostAt 424) = true := by decide +kernel
private theorem h_425 : hostCertOK (hostAt 425) = true := by decide +kernel
private theorem h_426 : hostCertOK (hostAt 426) = true := by decide +kernel
private theorem h_427 : hostCertOK (hostAt 427) = true := by decide +kernel
private theorem h_428 : hostCertOK (hostAt 428) = true := by decide +kernel
private theorem h_429 : hostCertOK (hostAt 429) = true := by decide +kernel
private theorem h_430 : hostCertOK (hostAt 430) = true := by decide +kernel
private theorem h_431 : hostCertOK (hostAt 431) = true := by decide +kernel
private theorem h_432 : hostCertOK (hostAt 432) = true := by decide +kernel
private theorem h_433 : hostCertOK (hostAt 433) = true := by decide +kernel
private theorem h_434 : hostCertOK (hostAt 434) = true := by decide +kernel
private theorem h_435 : hostCertOK (hostAt 435) = true := by decide +kernel
private theorem h_436 : hostCertOK (hostAt 436) = true := by decide +kernel
private theorem h_437 : hostCertOK (hostAt 437) = true := by decide +kernel
private theorem h_438 : hostCertOK (hostAt 438) = true := by decide +kernel
private theorem h_439 : hostCertOK (hostAt 439) = true := by decide +kernel
private theorem h_440 : hostCertOK (hostAt 440) = true := by decide +kernel
private theorem h_441 : hostCertOK (hostAt 441) = true := by decide +kernel
private theorem h_442 : hostCertOK (hostAt 442) = true := by decide +kernel
private theorem h_443 : hostCertOK (hostAt 443) = true := by decide +kernel
private theorem h_444 : hostCertOK (hostAt 444) = true := by decide +kernel
private theorem h_445 : hostCertOK (hostAt 445) = true := by decide +kernel
private theorem h_446 : hostCertOK (hostAt 446) = true := by decide +kernel
private theorem h_447 : hostCertOK (hostAt 447) = true := by decide +kernel
private theorem h_448 : hostCertOK (hostAt 448) = true := by decide +kernel
private theorem h_449 : hostCertOK (hostAt 449) = true := by decide +kernel
private theorem h_450 : hostCertOK (hostAt 450) = true := by decide +kernel
private theorem h_451 : hostCertOK (hostAt 451) = true := by decide +kernel
private theorem h_452 : hostCertOK (hostAt 452) = true := by decide +kernel
private theorem h_453 : hostCertOK (hostAt 453) = true := by decide +kernel
private theorem h_454 : hostCertOK (hostAt 454) = true := by decide +kernel
private theorem h_455 : hostCertOK (hostAt 455) = true := by decide +kernel
private theorem h_456 : hostCertOK (hostAt 456) = true := by decide +kernel
private theorem h_457 : hostCertOK (hostAt 457) = true := by decide +kernel
private theorem h_458 : hostCertOK (hostAt 458) = true := by decide +kernel
private theorem h_459 : hostCertOK (hostAt 459) = true := by decide +kernel
private theorem h_460 : hostCertOK (hostAt 460) = true := by decide +kernel
private theorem h_461 : hostCertOK (hostAt 461) = true := by decide +kernel
private theorem h_462 : hostCertOK (hostAt 462) = true := by decide +kernel
private theorem h_463 : hostCertOK (hostAt 463) = true := by decide +kernel
private theorem h_464 : hostCertOK (hostAt 464) = true := by decide +kernel
private theorem h_465 : hostCertOK (hostAt 465) = true := by decide +kernel
private theorem h_466 : hostCertOK (hostAt 466) = true := by decide +kernel
private theorem h_467 : hostCertOK (hostAt 467) = true := by decide +kernel
private theorem h_468 : hostCertOK (hostAt 468) = true := by decide +kernel
private theorem h_469 : hostCertOK (hostAt 469) = true := by decide +kernel
private theorem h_470 : hostCertOK (hostAt 470) = true := by decide +kernel
private theorem h_471 : hostCertOK (hostAt 471) = true := by decide +kernel
private theorem h_472 : hostCertOK (hostAt 472) = true := by decide +kernel
private theorem h_473 : hostCertOK (hostAt 473) = true := by decide +kernel
private theorem h_474 : hostCertOK (hostAt 474) = true := by decide +kernel
private theorem h_475 : hostCertOK (hostAt 475) = true := by decide +kernel
private theorem h_476 : hostCertOK (hostAt 476) = true := by decide +kernel

theorem shard09_ok (i : Nat) (hlo : 424 ≤ i) (hhi : i < 477) :
    hostCertOK (hostAt i) = true := by
  have hd : i - 424 < 53 := by omega
  have heq : i = 424 + (i - 424) := by omega
  rw [heq]
  match i - 424, hd with
  | 0, _ => exact h_424
  | 1, _ => exact h_425
  | 2, _ => exact h_426
  | 3, _ => exact h_427
  | 4, _ => exact h_428
  | 5, _ => exact h_429
  | 6, _ => exact h_430
  | 7, _ => exact h_431
  | 8, _ => exact h_432
  | 9, _ => exact h_433
  | 10, _ => exact h_434
  | 11, _ => exact h_435
  | 12, _ => exact h_436
  | 13, _ => exact h_437
  | 14, _ => exact h_438
  | 15, _ => exact h_439
  | 16, _ => exact h_440
  | 17, _ => exact h_441
  | 18, _ => exact h_442
  | 19, _ => exact h_443
  | 20, _ => exact h_444
  | 21, _ => exact h_445
  | 22, _ => exact h_446
  | 23, _ => exact h_447
  | 24, _ => exact h_448
  | 25, _ => exact h_449
  | 26, _ => exact h_450
  | 27, _ => exact h_451
  | 28, _ => exact h_452
  | 29, _ => exact h_453
  | 30, _ => exact h_454
  | 31, _ => exact h_455
  | 32, _ => exact h_456
  | 33, _ => exact h_457
  | 34, _ => exact h_458
  | 35, _ => exact h_459
  | 36, _ => exact h_460
  | 37, _ => exact h_461
  | 38, _ => exact h_462
  | 39, _ => exact h_463
  | 40, _ => exact h_464
  | 41, _ => exact h_465
  | 42, _ => exact h_466
  | 43, _ => exact h_467
  | 44, _ => exact h_468
  | 45, _ => exact h_469
  | 46, _ => exact h_470
  | 47, _ => exact h_471
  | 48, _ => exact h_472
  | 49, _ => exact h_473
  | 50, _ => exact h_474
  | 51, _ => exact h_475
  | 52, _ => exact h_476
  | _ + 53, h => exact absurd h (by omega)

end Perm2413Record.Cert
