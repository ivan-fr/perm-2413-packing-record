import Perm2413Record.Cert.Tables

namespace Perm2413Record.Cert

/-- Pure-kernel verification of canonical C_4-orbit hosts 371..423 (53 hosts). -/
private theorem h_371 : hostCertOK (hostAt 371) = true := by decide +kernel
private theorem h_372 : hostCertOK (hostAt 372) = true := by decide +kernel
private theorem h_373 : hostCertOK (hostAt 373) = true := by decide +kernel
private theorem h_374 : hostCertOK (hostAt 374) = true := by decide +kernel
private theorem h_375 : hostCertOK (hostAt 375) = true := by decide +kernel
private theorem h_376 : hostCertOK (hostAt 376) = true := by decide +kernel
private theorem h_377 : hostCertOK (hostAt 377) = true := by decide +kernel
private theorem h_378 : hostCertOK (hostAt 378) = true := by decide +kernel
private theorem h_379 : hostCertOK (hostAt 379) = true := by decide +kernel
private theorem h_380 : hostCertOK (hostAt 380) = true := by decide +kernel
private theorem h_381 : hostCertOK (hostAt 381) = true := by decide +kernel
private theorem h_382 : hostCertOK (hostAt 382) = true := by decide +kernel
private theorem h_383 : hostCertOK (hostAt 383) = true := by decide +kernel
private theorem h_384 : hostCertOK (hostAt 384) = true := by decide +kernel
private theorem h_385 : hostCertOK (hostAt 385) = true := by decide +kernel
private theorem h_386 : hostCertOK (hostAt 386) = true := by decide +kernel
private theorem h_387 : hostCertOK (hostAt 387) = true := by decide +kernel
private theorem h_388 : hostCertOK (hostAt 388) = true := by decide +kernel
private theorem h_389 : hostCertOK (hostAt 389) = true := by decide +kernel
private theorem h_390 : hostCertOK (hostAt 390) = true := by decide +kernel
private theorem h_391 : hostCertOK (hostAt 391) = true := by decide +kernel
private theorem h_392 : hostCertOK (hostAt 392) = true := by decide +kernel
private theorem h_393 : hostCertOK (hostAt 393) = true := by decide +kernel
private theorem h_394 : hostCertOK (hostAt 394) = true := by decide +kernel
private theorem h_395 : hostCertOK (hostAt 395) = true := by decide +kernel
private theorem h_396 : hostCertOK (hostAt 396) = true := by decide +kernel
private theorem h_397 : hostCertOK (hostAt 397) = true := by decide +kernel
private theorem h_398 : hostCertOK (hostAt 398) = true := by decide +kernel
private theorem h_399 : hostCertOK (hostAt 399) = true := by decide +kernel
private theorem h_400 : hostCertOK (hostAt 400) = true := by decide +kernel
private theorem h_401 : hostCertOK (hostAt 401) = true := by decide +kernel
private theorem h_402 : hostCertOK (hostAt 402) = true := by decide +kernel
private theorem h_403 : hostCertOK (hostAt 403) = true := by decide +kernel
private theorem h_404 : hostCertOK (hostAt 404) = true := by decide +kernel
private theorem h_405 : hostCertOK (hostAt 405) = true := by decide +kernel
private theorem h_406 : hostCertOK (hostAt 406) = true := by decide +kernel
private theorem h_407 : hostCertOK (hostAt 407) = true := by decide +kernel
private theorem h_408 : hostCertOK (hostAt 408) = true := by decide +kernel
private theorem h_409 : hostCertOK (hostAt 409) = true := by decide +kernel
private theorem h_410 : hostCertOK (hostAt 410) = true := by decide +kernel
private theorem h_411 : hostCertOK (hostAt 411) = true := by decide +kernel
private theorem h_412 : hostCertOK (hostAt 412) = true := by decide +kernel
private theorem h_413 : hostCertOK (hostAt 413) = true := by decide +kernel
private theorem h_414 : hostCertOK (hostAt 414) = true := by decide +kernel
private theorem h_415 : hostCertOK (hostAt 415) = true := by decide +kernel
private theorem h_416 : hostCertOK (hostAt 416) = true := by decide +kernel
private theorem h_417 : hostCertOK (hostAt 417) = true := by decide +kernel
private theorem h_418 : hostCertOK (hostAt 418) = true := by decide +kernel
private theorem h_419 : hostCertOK (hostAt 419) = true := by decide +kernel
private theorem h_420 : hostCertOK (hostAt 420) = true := by decide +kernel
private theorem h_421 : hostCertOK (hostAt 421) = true := by decide +kernel
private theorem h_422 : hostCertOK (hostAt 422) = true := by decide +kernel
private theorem h_423 : hostCertOK (hostAt 423) = true := by decide +kernel

theorem shard08_ok (i : Nat) (hlo : 371 ≤ i) (hhi : i < 424) :
    hostCertOK (hostAt i) = true := by
  have hd : i - 371 < 53 := by omega
  have heq : i = 371 + (i - 371) := by omega
  rw [heq]
  match i - 371, hd with
  | 0, _ => exact h_371
  | 1, _ => exact h_372
  | 2, _ => exact h_373
  | 3, _ => exact h_374
  | 4, _ => exact h_375
  | 5, _ => exact h_376
  | 6, _ => exact h_377
  | 7, _ => exact h_378
  | 8, _ => exact h_379
  | 9, _ => exact h_380
  | 10, _ => exact h_381
  | 11, _ => exact h_382
  | 12, _ => exact h_383
  | 13, _ => exact h_384
  | 14, _ => exact h_385
  | 15, _ => exact h_386
  | 16, _ => exact h_387
  | 17, _ => exact h_388
  | 18, _ => exact h_389
  | 19, _ => exact h_390
  | 20, _ => exact h_391
  | 21, _ => exact h_392
  | 22, _ => exact h_393
  | 23, _ => exact h_394
  | 24, _ => exact h_395
  | 25, _ => exact h_396
  | 26, _ => exact h_397
  | 27, _ => exact h_398
  | 28, _ => exact h_399
  | 29, _ => exact h_400
  | 30, _ => exact h_401
  | 31, _ => exact h_402
  | 32, _ => exact h_403
  | 33, _ => exact h_404
  | 34, _ => exact h_405
  | 35, _ => exact h_406
  | 36, _ => exact h_407
  | 37, _ => exact h_408
  | 38, _ => exact h_409
  | 39, _ => exact h_410
  | 40, _ => exact h_411
  | 41, _ => exact h_412
  | 42, _ => exact h_413
  | 43, _ => exact h_414
  | 44, _ => exact h_415
  | 45, _ => exact h_416
  | 46, _ => exact h_417
  | 47, _ => exact h_418
  | 48, _ => exact h_419
  | 49, _ => exact h_420
  | 50, _ => exact h_421
  | 51, _ => exact h_422
  | 52, _ => exact h_423
  | _ + 53, h => exact absurd h (by omega)

end Perm2413Record.Cert
