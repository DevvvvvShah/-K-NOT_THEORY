//! u2rs kernel: the sequential search (search.rs, gw3.rs, reducer.rs, cfg.rs).
//! It knows nothing about threads or I/O. The binary (main.rs, driver.rs) uses it.
//! A library crate so that Charon can translate the kernel alone (see ../AENEAS.md).
#![forbid(unsafe_code)]

pub mod cfg;
pub mod gw3;
pub mod libtab;
pub mod reducer;
pub mod search;
